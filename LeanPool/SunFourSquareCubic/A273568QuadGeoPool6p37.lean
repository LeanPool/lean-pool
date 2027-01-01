/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p37 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool37` for the quad geo pool6p37 case. -/
noncomputable abbrev gPool6p37_pool37_part_0000 : BasePool := (.leaf ⟨((-2135, 7760, 1880), (-7504,
    -2615, 2272), (2728, -1120, 7721)), 4, 3, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0001 : BasePool := (.leaf ⟨((5281, 6320, 692), (-4192,
    2785,
    6556), (4780, -4540, 4985)), 4, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0002 : BasePool := (.node gPool6p37_pool37_part_0000
    gPool6p37_pool37_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0003 : BasePool := (.leaf ⟨((-5191, -812, -6380), (-500,
    8225, -640), (6412, -16, -5215)), 4, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0004 : BasePool := (.leaf ⟨((4183, 3056, 6440), (-4144,
    -5033,
    5080), (5800, -5800, -1015)), 4, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0005 : BasePool := (.node gPool6p37_pool37_part_0003
    gPool6p37_pool37_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0006 : BasePool := (.node gPool6p37_pool37_part_0002
    gPool6p37_pool37_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0007 : BasePool := (.leaf ⟨((-1799, -5668, -5740),
    (8060, -1505, -1040), (-332, -5824, 5855)), 4, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0008 : BasePool := (.leaf ⟨((-7777, -2564, 1120),
    (1564, -6727, -4540), (2320, -4060, 6815)), 4, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0009 : BasePool := (.node gPool6p37_pool37_part_0007
    gPool6p37_pool37_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0010 : BasePool := (.leaf ⟨((7265, 1180, 3760),
    (2428, 4871, -6220), (-3104, 6572, 3935)), 4, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0011 : BasePool := (.leaf ⟨((1889, 3748, 7120), (2500,
    -7225, 3140), (7648, 1436, -2785)), 4, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0012 : BasePool := (.node gPool6p37_pool37_part_0010
    gPool6p37_pool37_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0013 : BasePool := (.node gPool6p37_pool37_part_0009
    gPool6p37_pool37_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0014 : BasePool := (.node gPool6p37_pool37_part_0006
    gPool6p37_pool37_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0015 : BasePool := (.leaf ⟨((-6919,
    -2708, -3620), (-1420, 7585, -2960), (4292, -1856, -6815)), 4, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0016 : BasePool := (.leaf ⟨((6497,
    5104, 220), (704, -1247, 8140), (5060, -6380, -1415)), 4, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0017 : BasePool := (.node gPool6p37_pool37_part_0015
    gPool6p37_pool37_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0018 : BasePool := (.leaf ⟨((6199,
    3968, -3760), (3200, 1975, 7360), (4432, -6976, -55)), 4, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0019 : BasePool := (.leaf ⟨((-6905, -2260,
    -3940), (2612, -7841, -80), (-3716, -1312, 7265)), 4, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0020 : BasePool := (.node gPool6p37_pool37_part_0018
    gPool6p37_pool37_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0021 : BasePool := (.node gPool6p37_pool37_part_0017
    gPool6p37_pool37_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0022 : BasePool := (.leaf ⟨((7351, 3632, 1040), (3760,
    -7255, -1240), (368, 1576, -8105)), 4, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0023 : BasePool := (.leaf ⟨((3647,
    5404, 5080), (-7004, 647, 4340), (2440, -6220, 4865)), 4, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0024 : BasePool := (.node gPool6p37_pool37_part_0022
    gPool6p37_pool37_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0025 : BasePool := (.leaf ⟨((3625,
    7424, -232), (-7360, 3625, 1000), (1000, -232, 8201)), 4, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0026 : BasePool := (.leaf ⟨((-6625, -3536,
    -3452), (4640, -2465, -6380), (1700, -7052, 3961)), 4, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0027 : BasePool := (.node gPool6p37_pool37_part_0025
    gPool6p37_pool37_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0028 : BasePool := (.node gPool6p37_pool37_part_0024
    gPool6p37_pool37_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0029 : BasePool := (.node gPool6p37_pool37_part_0021
    gPool6p37_pool37_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0030 : BasePool := (.node gPool6p37_pool37_part_0014
    gPool6p37_pool37_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0031 : BasePool := (.leaf ⟨((7465, 3080, 1760), (-3080,
    3593, 6776), (1760, -6776, 4393)), 4, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0032 : BasePool := (.leaf ⟨((-2785, 5008, 5956), (3520,
    -4831, 5708), (6940, 4460, -505)), 4, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0033 : BasePool := (.node gPool6p37_pool37_part_0031
    gPool6p37_pool37_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0034 : BasePool := (.leaf ⟨((5215, 4340, -4720), (-3860,
    6983, 2156), (5120, 844, 6433)), 4, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0035 : BasePool := (.leaf ⟨((-3655, -4292, -6044),
    (-4540,
    -4031, 5608), (-5860, 5800, -575)), 4, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0036 : BasePool := (.node gPool6p37_pool37_part_0034
    gPool6p37_pool37_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0037 : BasePool := (.node gPool6p37_pool37_part_0033
    gPool6p37_pool37_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0038 : BasePool := (.leaf ⟨((-6185, -3808, 3944), (-2720,
    -3031, -7192), (4760, -6680, 1015)), 4, 6, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0039 : BasePool := (.leaf ⟨((3625, -7192, 1856), (-7400,
    -3319, 1592), (-640, -2360, -7895)), 4, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0040 : BasePool := (.node gPool6p37_pool37_part_0038
    gPool6p37_pool37_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0041 : BasePool := (.leaf ⟨((1827, 7830, -1914), (-6786,
    435, -4698), (-4350, 2610, 6525)), 0, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0042 : BasePool := (.leaf ⟨((-5887, -5684, 1160), (116,
    1537, 8120), (-5800, 5800, -1015)), 3, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0043 : BasePool := (.node gPool6p37_pool37_part_0041
    gPool6p37_pool37_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0044 : BasePool := (.node gPool6p37_pool37_part_0040
    gPool6p37_pool37_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0045 : BasePool := (.node gPool6p37_pool37_part_0037
    gPool6p37_pool37_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0046 : BasePool := (.leaf ⟨((6815, 4060, -2320), (4060,
    -3103, 6496), (2320, -6496, -4553)),
    3, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0047 : BasePool := (.leaf ⟨((893, 8170, -874), (6650,
    -1235,
    -4750), (-4826, -190, -6707)), 3, 3, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0048 : BasePool := (.node gPool6p37_pool37_part_0046
    gPool6p37_pool37_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0049 : BasePool := (.leaf ⟨((-7225, -1100, 3860), (2500,
    4985, 6100), (-3140, 6500, -4025)), 3, 0,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0050 : BasePool := (.leaf ⟨((4985, -3020, -5860), (-1660,
    6535, -4780), (6380, 4060, 3335)), 3, 0, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0051 : BasePool := (.node gPool6p37_pool37_part_0049
    gPool6p37_pool37_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0052 : BasePool := (.node gPool6p37_pool37_part_0048
    gPool6p37_pool37_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0053 : BasePool := (.leaf ⟨((3455, 5740, -4840), (-4460,
    5855, 3760), (6040, 1040, 5545)),
    3, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0054 : BasePool := (.leaf ⟨((-2115, -5310, -5970), (7290,
    1245, -3690), (3270, -6210, 4365)), 0, 0,
    15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0055 : BasePool := (.node gPool6p37_pool37_part_0053
    gPool6p37_pool37_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0056 : BasePool := (.leaf ⟨((6625, 640, -4900), (4640,
    -3625, 5800), (-1700, -7400, -3265)), 2,
    0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0057 : BasePool := (.leaf ⟨((-6185, 5480, 160), (-1960,
    -1985, -7780), (-5120, -5860, 2785)), 3, 0, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0058 : BasePool := (.node gPool6p37_pool37_part_0056
    gPool6p37_pool37_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0059 : BasePool := (.node gPool6p37_pool37_part_0055
    gPool6p37_pool37_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0060 : BasePool := (.node gPool6p37_pool37_part_0052
    gPool6p37_pool37_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0061 : BasePool := (.node gPool6p37_pool37_part_0045
    gPool6p37_pool37_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0062 : BasePool := (.node gPool6p37_pool37_part_0030
    gPool6p37_pool37_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0063 : BasePool := (.leaf ⟨((-435, 7470, -3510), (6786,
    -1677,
    -4410), (-4698, -3114, -6045)), 0, 1, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0064 : BasePool := (.leaf ⟨((6525, 1914, -4698), (-4950,
    4077,
    -5214), (1110, 6930, 4365)), 0, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0065 : BasePool := (.node gPool6p37_pool37_part_0063
    gPool6p37_pool37_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0066 : BasePool := (.leaf ⟨((-4865, -5080, -4340), (6440,
    -2135, -4720), (1780, -6160, 5215)), 3, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0067 : BasePool := (.leaf ⟨((-2465, -7540, 2320), (1420,
    -2815, -7640), (7760, -1880, 2135)), 3, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0068 : BasePool := (.node gPool6p37_pool37_part_0066
    gPool6p37_pool37_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0069 : BasePool := (.node gPool6p37_pool37_part_0065
    gPool6p37_pool37_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0070 : BasePool := (.leaf ⟨((6525, -4350,
    -2610), (-3294, -6867, 3210), (-3858, -1494, -7155)), 0, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0071 : BasePool := (.leaf ⟨((-5715, 3510,
    -4830), (-1002, -7155, -4014), (-5886, -2190, 5373)), 0, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0072 : BasePool := (.node gPool6p37_pool37_part_0070
    gPool6p37_pool37_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0073 : BasePool := (.leaf ⟨((-3027,
    4950, 5886), (-7686, -1725, -2502), (-270, -6390, 5235)), 0, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0074 : BasePool := (.leaf ⟨((-1827, 7830,
    -1914), (7914, 2115, 1098), (1530, -1590, -7965)), 0, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0075 : BasePool := (.node gPool6p37_pool37_part_0073
    gPool6p37_pool37_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0076 : BasePool := (.node gPool6p37_pool37_part_0072
    gPool6p37_pool37_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0077 : BasePool := (.node gPool6p37_pool37_part_0069
    gPool6p37_pool37_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0078 : BasePool := (.leaf ⟨((-3501, 6210, -4182), (6990,
    4365, 630), (2682, -3270, -7101)), 0, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0079 : BasePool := (.leaf ⟨((7347, 3690, -846), (3654,
    -7395, -522), (-990, 90, -8205)), 0, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0080 : BasePool := (.node gPool6p37_pool37_part_0078
    gPool6p37_pool37_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0081 : BasePool := (.leaf ⟨((-2835, 2238, 7434), (1890,
    7875, -1650), (-7530, 1134, -3213)), 0, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0082 : BasePool := (.leaf ⟨((-1485, -4050, 7050), (-2190,
    7101, 3618), (-7830, -1218, -2349)), 0, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0083 : BasePool := (.node gPool6p37_pool37_part_0081
    gPool6p37_pool37_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0084 : BasePool := (.node gPool6p37_pool37_part_0080
    gPool6p37_pool37_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0085 : BasePool := (.leaf ⟨((1485, -5634, -5862), (-8130,
    -963, -1134), (90, 5970, -5715)), 0, 5, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0086 : BasePool := (.leaf ⟨((4365, 2562, -6534), (-6210,
    4995, -2190), (3270, 6066, 4563)), 0, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0087 : BasePool := (.node gPool6p37_pool37_part_0085
    gPool6p37_pool37_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0088 : BasePool := (.leaf ⟨((377, -6364, 5260), (-3364,
    -4927, -5720), (7540, -1880, -2815)), 2, 1, 5,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0089 : BasePool := (.leaf ⟨((-1247, 5104, 6380), (-704,
    -6497, 5060), (8140, 220, 1415)), 2, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0090 : BasePool := (.node gPool6p37_pool37_part_0088
    gPool6p37_pool37_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0091 : BasePool := (.node gPool6p37_pool37_part_0087
    gPool6p37_pool37_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0092 : BasePool := (.node gPool6p37_pool37_part_0084
    gPool6p37_pool37_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0093 : BasePool := (.node gPool6p37_pool37_part_0077
    gPool6p37_pool37_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0094 : BasePool := (.leaf ⟨((1081, -4292, 6980), (-2780,
    -6815, -3760), (7708, -1856,
    -2335)), 2, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0095 : BasePool := (.leaf ⟨((5047, 6496, 800), (6304,
    -4553,
    -2800), (-1760, 2320, -7735)),
    2, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0096 : BasePool := (.node gPool6p37_pool37_part_0094
    gPool6p37_pool37_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0097 : BasePool := (.leaf ⟨((-6535, -4780, 1660), (-4852,
    6689, 160), (-1436, -848,
    -8095)), 2, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0098 : BasePool := (.leaf ⟨((-4295, -2324, 6668), (-140,
    -7775, -2800), (7060, -1568,
    4001)), 2, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0099 : BasePool := (.node gPool6p37_pool37_part_0097
    gPool6p37_pool37_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0100 : BasePool := (.node gPool6p37_pool37_part_0096
    gPool6p37_pool37_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0101 : BasePool := (.leaf ⟨((-5945, -4676, 3332), (-4060,
    6815, 2320),
    (-4060, 32, -7199)), 2, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0102 : BasePool := (.leaf ⟨((2615, -1120, -7760), (-7840,
    -457, -2576), (-80,
    8176, -1207)), 2, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0103 : BasePool := (.node gPool6p37_pool37_part_0101
    gPool6p37_pool37_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0104 : BasePool := (.leaf ⟨((-3625, 5216, -5288), (4640,
    6185, 2920), (5800,
    -1688, -5641)), 2, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0105 : BasePool := (.leaf ⟨((97, -5104, -6500), (8096,
    -1247, 1100), (-1660,
    -6380, 4985)), 3, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0106 : BasePool := (.node gPool6p37_pool37_part_0104
    gPool6p37_pool37_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0107 : BasePool := (.node gPool6p37_pool37_part_0103
    gPool6p37_pool37_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0108 : BasePool := (.node gPool6p37_pool37_part_0100
    gPool6p37_pool37_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0109 : BasePool := (.leaf ⟨((-1537, -116, 8120), (8116,
    263,
    1540), (-280, 8260, 65)), 3, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0110 : BasePool := (.leaf ⟨((-5945, -4060, 4060), (-4508,
    -319, -6920),
    (3556, -7192, -1985)), 3, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0111 : BasePool := (.node gPool6p37_pool37_part_0109
    gPool6p37_pool37_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0112 : BasePool := (.leaf ⟨((3745, -640, -7340), (4688,
    6559, 1820),
    (5684, -4988, 3335)), 3, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0113 : BasePool := (.leaf ⟨((-1505, -7840, 2140), (7472,
    -479, 3500),
    (-3196, 2572, 7175)), 3, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0114 : BasePool := (.node gPool6p37_pool37_part_0112
    gPool6p37_pool37_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0115 : BasePool := (.node gPool6p37_pool37_part_0111
    gPool6p37_pool37_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0116 : BasePool := (.leaf ⟨((-647, 7004, -4340), (5404,
    3647, 5080), (6220, -2440, -4865)), 3, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0117 : BasePool := (.leaf ⟨((-5545, 6040, 1040), (5912,
    5641,
    -1240), (-1616, -88, -8105)), 3, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0118 : BasePool := (.node gPool6p37_pool37_part_0116
    gPool6p37_pool37_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0119 : BasePool := (.leaf ⟨((3871, -4720, 5572), (-2272,
    5215, 5996), (-6940, -4340, 1145)), 3, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0120 : BasePool := (.leaf ⟨((4729, -4060, 5428), (-1628,
    -7105,
    -3896), (6580, 1160, -4865)), 3, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0121 : BasePool := (.node gPool6p37_pool37_part_0119
    gPool6p37_pool37_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0122 : BasePool := (.node gPool6p37_pool37_part_0118
    gPool6p37_pool37_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0123 : BasePool := (.node gPool6p37_pool37_part_0115
    gPool6p37_pool37_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0124 : BasePool := (.node gPool6p37_pool37_part_0108
    gPool6p37_pool37_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0125 : BasePool := (.node gPool6p37_pool37_part_0093
    gPool6p37_pool37_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0126 : BasePool := (.node gPool6p37_pool37_part_0062
    gPool6p37_pool37_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0127 : BasePool := (.leaf ⟨((-8201, -232, 1000), (-1000,
    3625, -7360), (-232, -7424, -3625)), 3, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0128 : BasePool := (.leaf ⟨((-575, -7900, -2360), (4252,
    -2311, 6700), (-7064, -748, 4225)), 3, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0129 : BasePool := (.node gPool6p37_pool37_part_0127
    gPool6p37_pool37_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0130 : BasePool := (.leaf ⟨((-2519, -6208, 4840), (7360,
    -55, 3760), (-2792, 5456, 5545)), 3, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0131 : BasePool := (.leaf ⟨((-1495, -6440, -4960), (728,
    -5129, 6440), (-8096, 728, 1495)), 3, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0132 : BasePool := (.node gPool6p37_pool37_part_0130
    gPool6p37_pool37_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0133 : BasePool := (.node gPool6p37_pool37_part_0129
    gPool6p37_pool37_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0134 : BasePool := (.leaf ⟨((-4001, 1268, 7120), (20,
    -8135,
    1460), (7232, 724, 3935)), 3, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0135 : BasePool := (.leaf ⟨((-6335, -3448, 4036), (-5080,
    5761, -3052), (-1540, -4820, -6535)), 3, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0136 : BasePool := (.node gPool6p37_pool37_part_0134
    gPool6p37_pool37_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0137 : BasePool := (.leaf ⟨((-1735, 7900, 1700), (1700,
    -1343, 7976), (7900, 2024, -1343)), 3, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0138 : BasePool := (.leaf ⟨((-1015, 8200, 200), (8120,
    1033,
    -1144), (-1160, 56, -8183)), 3, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0139 : BasePool := (.node gPool6p37_pool37_part_0137
    gPool6p37_pool37_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0140 : BasePool := (.node gPool6p37_pool37_part_0136
    gPool6p37_pool37_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0141 : BasePool := (.node gPool6p37_pool37_part_0133
    gPool6p37_pool37_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0142 : BasePool := (.leaf ⟨((-5945, 4508, 3556), (4060,
    -319, 7192), (4060, 6920, -1985)), 3, 6,
    16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0143 : BasePool := (.leaf ⟨((-1985, -7780, 1960), (-5860,
    2785, 5120), (-5480, -160, -6185)), 3, 0, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0144 : BasePool := (.node gPool6p37_pool37_part_0142
    gPool6p37_pool37_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0145 : BasePool := (.leaf ⟨((-5335, 4640, -4280), (3520,
    -2465, -7060), (-5240, -6380, -385)), 2, 0,
    1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0146 : BasePool := (.leaf ⟨((-5335, -640, 6280), (-2080,
    -7585, -2540), (5960, -3220, 4735)), 2, 0, 19,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0147 : BasePool := (.node gPool6p37_pool37_part_0145
    gPool6p37_pool37_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0148 : BasePool := (.node gPool6p37_pool37_part_0144
    gPool6p37_pool37_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0149 : BasePool := (.leaf ⟨((-6093, 3426, -4410), (3870,
    -2115, -6990), (-4026, -7218,
    -45)), 0, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0150 : BasePool := (.leaf ⟨((-3415, -3760, 6520), (2320,
    -7337, -3016), (7160, 584, 4087)),
    2, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0151 : BasePool := (.node gPool6p37_pool37_part_0149
    gPool6p37_pool37_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0152 : BasePool := (.leaf ⟨((3625, -1856, -7192), (-640,
    7895, -2360), (7400, 1592,
    3319)), 2, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0153 : BasePool := (.leaf ⟨((-1849, -5732, 5660), (-5060,
    5345, 3760), (-6268, -2624,
    -4705)), 3, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0154 : BasePool := (.node gPool6p37_pool37_part_0152
    gPool6p37_pool37_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0155 : BasePool := (.node gPool6p37_pool37_part_0151
    gPool6p37_pool37_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0156 : BasePool := (.node gPool6p37_pool37_part_0148
    gPool6p37_pool37_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0157 : BasePool := (.node gPool6p37_pool37_part_0141
    gPool6p37_pool37_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0158 : BasePool := (.leaf ⟨((2465, 2320, -7540), (-5792,
    -4831, -3380), (-5356, 6292, 185)), 3, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0159 : BasePool := (.leaf ⟨((-2233, 4756, 6380), (-6844,
    2233,
    -4060), (-4060, -6380, 3335)), 3, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0160 : BasePool := (.node gPool6p37_pool37_part_0158
    gPool6p37_pool37_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0161 : BasePool := (.leaf ⟨((-1537, -5800, -5684),
    (-8120,
    1015, 1160), (-116, 5800, -5887)), 2, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0162 : BasePool := (.leaf ⟨((-4735, -5800, -3500), (1000,
    3625,
    -7360), (6700, -4640, -1375)), 2, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0163 : BasePool := (.node gPool6p37_pool37_part_0161
    gPool6p37_pool37_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0164 : BasePool := (.node gPool6p37_pool37_part_0160
    gPool6p37_pool37_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0165 : BasePool := (.leaf ⟨((7615, -580, 3160),
    (-1340, 6815, 4480), (-2920, -4640, 6185)), 3, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0166 : BasePool := (.leaf ⟨((-4295, 140, 7060), (-3940,
    -6905, -2260), (5860, -4540, 3655)), 3, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0167 : BasePool := (.node gPool6p37_pool37_part_0165
    gPool6p37_pool37_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0168 : BasePool := (.leaf ⟨((7293, 1674, 3510),
    (3510, -6045, -4410), (1674, 5382, -6045)), 0, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0169 : BasePool := (.leaf ⟨((7265, -80, -3940), (1312,
    7841, 2260), (3716, -2612, 6905)), 3, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0170 : BasePool := (.node gPool6p37_pool37_part_0168
    gPool6p37_pool37_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0171 : BasePool := (.node gPool6p37_pool37_part_0167
    gPool6p37_pool37_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0172 : BasePool := (.node gPool6p37_pool37_part_0164
    gPool6p37_pool37_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0173 : BasePool := (.leaf ⟨((4393, 1760,
    -6776), (-1760, -7465, -3080), (-6776, 3080, -3593)), 3, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0174 : BasePool := (.leaf ⟨((7395, 522,
    -3654), (2610, -6525, 4350), (-2610, -5046, -6003)), 0, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0175 : BasePool := (.node gPool6p37_pool37_part_0173
    gPool6p37_pool37_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0176 : BasePool := (.leaf ⟨((-2925,
    -4350, 6390), (5454, -6003, -1590), (5478, 3654, 4995)), 0, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0177 : BasePool := (.leaf ⟨((-45, 4026,
    7218), (4410, -6093, 3426), (6990, 3870, -2115)), 0, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0178 : BasePool := (.node gPool6p37_pool37_part_0176
    gPool6p37_pool37_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0179 : BasePool := (.node gPool6p37_pool37_part_0175
    gPool6p37_pool37_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0180 : BasePool := (.leaf ⟨((-457, -1120, 8176), (7840,
    -2615, 80), (2576, 7760, 1207)), 2, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0181 : BasePool := (.leaf ⟨((1415,
    -220, 8140), (-5060, -6497, 704), (6380, -5104, -1247)), 2, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0182 : BasePool := (.node gPool6p37_pool37_part_0180
    gPool6p37_pool37_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0183 : BasePool := (.leaf ⟨((-1,
    1432, -8140), (2920, -7615, -1340), (-7732, -2876, -505)), 3, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0184 : BasePool := (.leaf ⟨((-1193,
    200, 8176), (-8120, -1015, -1160), (976, -8200, 343)), 3, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0185 : BasePool := (.node gPool6p37_pool37_part_0183
    gPool6p37_pool37_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0186 : BasePool := (.node gPool6p37_pool37_part_0182
    gPool6p37_pool37_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0187 : BasePool := (.node gPool6p37_pool37_part_0179
    gPool6p37_pool37_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0188 : BasePool := (.node gPool6p37_pool37_part_0172
    gPool6p37_pool37_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0189 : BasePool := (.node gPool6p37_pool37_part_0157
    gPool6p37_pool37_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0190 : BasePool := (.leaf ⟨((-3935, 6740, -2720), (-1460,
    2297, 7804), (7120, 4196, 97)), 3, 6, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0191 : BasePool := (.leaf ⟨((-1015, 3944, 7192), (1160,
    -7105, 4060), (8120, 1508, 319)), 2, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0192 : BasePool := (.node gPool6p37_pool37_part_0190
    gPool6p37_pool37_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0193 : BasePool := (.leaf ⟨((1015, 1160, -8120), (5800,
    -5887, -116), (-5800, -5684, -1537)), 3, 5, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0194 : BasePool := (.leaf ⟨((6525, -1914, -4698), (4350,
    -1827, 6786), (-2610, -7830, -435)), 0, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0195 : BasePool := (.node gPool6p37_pool37_part_0193
    gPool6p37_pool37_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0196 : BasePool := (.node gPool6p37_pool37_part_0192
    gPool6p37_pool37_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0197 : BasePool := (.leaf ⟨((2335, -6880, 3940), (-7840,
    -2615, 80), (1180, -3760, -7265)), 3, 0,
    2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0198 : BasePool := (.leaf ⟨((65, -6440, 5180), (-8120,
    -1015, -1160), (1540, -5080, -6335)), 3, 0, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0199 : BasePool := (.node gPool6p37_pool37_part_0197
    gPool6p37_pool37_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0200 : BasePool := (.leaf ⟨((-45, -1110, 8190), (666,
    8163,
    1110), (-8238, 666, 45)), 0, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0201 : BasePool := (.leaf ⟨((-7965, -1530, -1590),
    (-1914,
    1827, 7830), (-1098, 7914, -2115)), 0, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0202 : BasePool := (.node gPool6p37_pool37_part_0200
    gPool6p37_pool37_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0203 : BasePool := (.node gPool6p37_pool37_part_0199
    gPool6p37_pool37_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0204 : BasePool := (.node gPool6p37_pool37_part_0196
    gPool6p37_pool37_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0205 : BasePool := (.leaf ⟨((7199, -860, 3968), (1532,
    -6905, -4276), (3760, 4460, -5855)),
    3, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0206 : BasePool := (.leaf ⟨((-319, -1508, 8120), (2020,
    7865, 1540), (-8008, 2044, 65)), 3, 4, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0207 : BasePool := (.node gPool6p37_pool37_part_0205
    gPool6p37_pool37_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0208 : BasePool := (.leaf ⟨((-3625, 7192, 1856), (-5800,
    -4031, 4292), (4640, 580, 6815)), 3, 5, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0209 : BasePool := (.leaf ⟨((-2135, 7760, -1880), (-2320,
    -2465, -7540), (-7640, -1420, 2815)), 3, 0, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0210 : BasePool := (.node gPool6p37_pool37_part_0208
    gPool6p37_pool37_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0211 : BasePool := (.node gPool6p37_pool37_part_0207
    gPool6p37_pool37_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0212 : BasePool := (.leaf ⟨((5571, 4722, 3870), (-1278,
    -4221, 6990), (5970, -5310, -2115)),
    0, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0213 : BasePool := (.leaf ⟨((3385, 7420, 1340), (7540,
    -3335, -580), (20, 1460, -8135)), 2, 0, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0214 : BasePool := (.node gPool6p37_pool37_part_0212
    gPool6p37_pool37_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0215 : BasePool := (.leaf ⟨((-5215, 6380, 640), (-3860,
    -2465, -6880), (-5120, -4640, 4535)), 2, 0,
    15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0216 : BasePool := (.leaf ⟨((-6051, -1530, -5418),
    (-4950,
    5235, 4050), (2682, 6210, -4749)), 0, 2, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0217 : BasePool := (.node gPool6p37_pool37_part_0215
    gPool6p37_pool37_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0218 : BasePool := (.node gPool6p37_pool37_part_0214
    gPool6p37_pool37_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0219 : BasePool := (.node gPool6p37_pool37_part_0211
    gPool6p37_pool37_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0220 : BasePool := (.node gPool6p37_pool37_part_0204
    gPool6p37_pool37_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0221 : BasePool := (.leaf ⟨((3213, 1650, -7434), (-1134,
    -7875, -2238),
    (-7530, 1890, -2835)), 0, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0222 : BasePool := (.leaf ⟨((-3555, -2610, -6990), (5646,
    -6003, -630),
    (-4878, -5046, 4365)), 0, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0223 : BasePool := (.node gPool6p37_pool37_part_0221
    gPool6p37_pool37_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0224 : BasePool := (.leaf ⟨((5825, -5800, -860), (4808,
    4031, 5380),
    (-3356, -4292, 6215)), 2, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0225 : BasePool := (.leaf ⟨((-3655, 116, -7412), (-7060,
    2465, 3520), (2260,
    7888, -991)), 2, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0226 : BasePool := (.node gPool6p37_pool37_part_0224
    gPool6p37_pool37_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0227 : BasePool := (.node gPool6p37_pool37_part_0223
    gPool6p37_pool37_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0228 : BasePool := (.leaf ⟨((2975, -2300, -7360), (-4508,
    -6919,
    340), (-6256, 3892, -3745)), 3, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0229 : BasePool := (.leaf ⟨((4985, -1100, 6500), (3380,
    7423, -1336),
    (-5660, 3464, 4927)), 3, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0230 : BasePool := (.node gPool6p37_pool37_part_0228
    gPool6p37_pool37_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0231 : BasePool := (.leaf ⟨((5945, -812, 5684), (140,
    -8159,
    -1312),
    (5740, 1040, -5855)), 3, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0232 : BasePool := (.leaf ⟨((-2495, 1796, 7672), (-4540,
    -6905, 140), (6440,
    -4172, 3071)), 3, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0233 : BasePool := (.node gPool6p37_pool37_part_0231
    gPool6p37_pool37_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0234 : BasePool := (.node gPool6p37_pool37_part_0230
    gPool6p37_pool37_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0235 : BasePool := (.node gPool6p37_pool37_part_0227
    gPool6p37_pool37_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0236 : BasePool := (.leaf ⟨((8163, -1266, 270), (-990,
    -4995, 6510), (-834, -6462, -5085)), 0, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0237 : BasePool := (.leaf ⟨((7081, 2008, -3760), (-680,
    -6665,
    -4840), (-4208, 4456, -5545)), 2, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0238 : BasePool := (.node gPool6p37_pool37_part_0236
    gPool6p37_pool37_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0239 : BasePool := (.leaf ⟨((2695, -5828, 5204), (-3740,
    3871, 6272), (-6860, -4400, -1375)), 2, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0240 : BasePool := (.leaf ⟨((-3071, 4172, -6440), (140,
    -6905,
    -4540), (-7672, -1796, 2495)), 3, 1, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0241 : BasePool := (.node gPool6p37_pool37_part_0239
    gPool6p37_pool37_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0242 : BasePool := (.node gPool6p37_pool37_part_0238
    gPool6p37_pool37_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0243 : BasePool := (.leaf ⟨((4031, 4292, 5800),
    (-580, 6815, -4640), (-7192, 1856, 3625)), 2, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0244 : BasePool := (.leaf ⟨((6061, -1102, -5510), (4750,
    -3325, 5890), (-3002, -7486, -1805)), 3, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0245 : BasePool := (.node gPool6p37_pool37_part_0243
    gPool6p37_pool37_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0246 : BasePool := (.leaf ⟨((-45, -1110, 8190),
    (-6990, -4365, -630), (4410, -6930, -915)), 0, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0247 : BasePool := (.leaf ⟨((2975, -2300, -7360),
    (-2300, 7265, -3200), (7360, 3200, 1975)), 3, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0248 : BasePool := (.node gPool6p37_pool37_part_0246
    gPool6p37_pool37_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0249 : BasePool := (.node gPool6p37_pool37_part_0245
    gPool6p37_pool37_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0250 : BasePool := (.node gPool6p37_pool37_part_0242
    gPool6p37_pool37_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0251 : BasePool := (.node gPool6p37_pool37_part_0235
    gPool6p37_pool37_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0252 : BasePool := (.node gPool6p37_pool37_part_0220
    gPool6p37_pool37_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0253 : BasePool := (.node gPool6p37_pool37_part_0189
    gPool6p37_pool37_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0254 : BasePool := (.node gPool6p37_pool37_part_0126
    gPool6p37_pool37_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0255 : BasePool := (.leaf ⟨((6045, -1890, -5310), (-5454,
    3,
    -6210), (1422, 8046, -1245)),
    0, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0256 : BasePool := (.leaf ⟨((6723, 1914, -4410), (-1350,
    -6525, -4890), (-4614, 4698, -4995)), 0,
    1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0257 : BasePool := (.node gPool6p37_pool37_part_0255
    gPool6p37_pool37_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0258 : BasePool := (.leaf ⟨((-6045, 1674, -5382), (3510,
    7293, -1674), (4410, -3510, -6045)),
    0, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0259 : BasePool := (.leaf ⟨((5113, 3916, 5180), (5684,
    -5887, -1160), (3140, 4280, -6335)), 2, 4,
    2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0260 : BasePool := (.node gPool6p37_pool37_part_0258
    gPool6p37_pool37_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0261 : BasePool := (.node gPool6p37_pool37_part_0257
    gPool6p37_pool37_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0262 : BasePool := (.leaf ⟨((-2015, 1760, -7820), (4400,
    -6497, -2596), (-6700, -4796,
    647)), 3, 5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0263 : BasePool := (.leaf ⟨((-6815, -3248, -3364), (4480,
    -6239, -3052), (-1340, -4340,
    6905)), 2, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0264 : BasePool := (.node gPool6p37_pool37_part_0262
    gPool6p37_pool37_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0265 : BasePool := (.leaf ⟨((7879, -1828, -1700), (-580,
    -6815, 4640), (-2428,
    -4304, -6625)), 3, 1, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0266 : BasePool := (.leaf ⟨((-4151, 1232, -7040), (4400,
    -5975, -3640), (-5632,
    -5576, 2345)), 3, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0267 : BasePool := (.node gPool6p37_pool37_part_0265
    gPool6p37_pool37_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0268 : BasePool := (.node gPool6p37_pool37_part_0264
    gPool6p37_pool37_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0269 : BasePool := (.node gPool6p37_pool37_part_0261
    gPool6p37_pool37_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0270 : BasePool := (.leaf ⟨((-3629, -4522, -5890),
    (-5510,
    -2755, 5510), (-4978, 6346, -1805)), 4, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0271 : BasePool := (.leaf ⟨((3935, 3760, 6220), (7120,
    -3415,
    -2440), (1460, 6520, -4865)), 4, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0272 : BasePool := (.node gPool6p37_pool37_part_0270
    gPool6p37_pool37_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0273 : BasePool := (.leaf ⟨((3455, 6040, 4460), (-4840,
    5545,
    -3760), (-5740, -1040, 5855)), 3, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0274 : BasePool := (.leaf ⟨((-5139, -2502, -5970),
    (-3702,
    7389,
    90), (5310, 2730, -5715)), 0, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0275 : BasePool := (.node gPool6p37_pool37_part_0273
    gPool6p37_pool37_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0276 : BasePool := (.node gPool6p37_pool37_part_0272
    gPool6p37_pool37_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0277 : BasePool := (.leaf ⟨((7827, 1350, 2286), (486,
    -7725, 2898), (2610, -2610, -7395)), 0, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0278 : BasePool := (.leaf ⟨((6381, -4158, 3210), (-1758,
    3069,
    7470), (-4950, -6450, 1485)), 0, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0279 : BasePool := (.node gPool6p37_pool37_part_0277
    gPool6p37_pool37_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0280 : BasePool := (.leaf ⟨((-4183, 3056, -6440), (4144,
    -5033, -5080), (-5800, -5800, 1015)), 2, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0281 : BasePool := (.leaf ⟨((-319, 7900, 2408), (-1508,
    -2425,
    7756), (8120, -140, 1535)), 3, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0282 : BasePool := (.node gPool6p37_pool37_part_0280
    gPool6p37_pool37_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0283 : BasePool := (.node gPool6p37_pool37_part_0279
    gPool6p37_pool37_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0284 : BasePool := (.node gPool6p37_pool37_part_0276
    gPool6p37_pool37_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0285 : BasePool := (.node gPool6p37_pool37_part_0269
    gPool6p37_pool37_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0286 : BasePool := (.leaf ⟨((-4735,
    1000, -6700), (680, -8063, -1684), (-6740, -1516, 4537)), 3, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0287 : BasePool := (.leaf ⟨((2615, 5536,
    5552), (4640, 3625, -5800), (-6320, 4952, -1961)), 3, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0288 : BasePool := (.node gPool6p37_pool37_part_0286
    gPool6p37_pool37_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0289 : BasePool := (.leaf ⟨((6017,
    -2156, -5240), (4756, -2233, 6380), (-3080, -7660, -385)), 4, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0290 : BasePool := (.leaf ⟨((-1823,
    -7364, -3280), (-8036, 1927, 140), (640, 3220, -7585)), 2, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0291 : BasePool := (.node gPool6p37_pool37_part_0289
    gPool6p37_pool37_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0292 : BasePool := (.node gPool6p37_pool37_part_0288
    gPool6p37_pool37_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0293 : BasePool := (.leaf ⟨((-185, -6020, 5660), (-220,
    5663, 6016), (-8260, -16, -287)), 2, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0294 : BasePool := (.leaf ⟨((45,
    -4410, 6990), (-4026, 6093, 3870), (-7218, -3426, -2115)), 0, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0295 : BasePool := (.node gPool6p37_pool37_part_0293
    gPool6p37_pool37_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0296 : BasePool := (.leaf ⟨((-4705, 3760, 5660), (6752,
    3361, 3380), (-764, 6548, -4985)), 3, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0297 : BasePool := (.leaf ⟨((-8205, -522, 846), (-90,
    7395,
    3690), (-990, 3654, -7347)), 0, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0298 : BasePool := (.node gPool6p37_pool37_part_0296
    gPool6p37_pool37_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0299 : BasePool := (.node gPool6p37_pool37_part_0295
    gPool6p37_pool37_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0300 : BasePool := (.node gPool6p37_pool37_part_0292
    gPool6p37_pool37_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0301 : BasePool := (.leaf ⟨((-4883, 2470, 6194), (-6650,
    -1235, -4750), (-494, -7790, 2717)), 2, 3, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0302 : BasePool := (.leaf ⟨((3325, 1862, 7334), (6650,
    -4541, -1862), (3610, 6650, -3325)), 4, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0303 : BasePool := (.node gPool6p37_pool37_part_0301
    gPool6p37_pool37_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0304 : BasePool := (.leaf ⟨((1015, 5800, 5800), (1160,
    -5887, 5684), (8120, 116, -1537)), 1, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0305 : BasePool := (.leaf ⟨((7105, 4060, -1160), (1508,
    -319, 8120), (3944, -7192, -1015)), 1, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0306 : BasePool := (.node gPool6p37_pool37_part_0304
    gPool6p37_pool37_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0307 : BasePool := (.node gPool6p37_pool37_part_0303
    gPool6p37_pool37_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0308 : BasePool := (.leaf ⟨((5795, -5662, 1634), (-5890,
    -5491, 1862), (-190, -2470, -7885)), 1, 5, 0,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0309 : BasePool := (.leaf ⟨((5945, 140, -5740), (4060,
    -5945, 4060), (-4060, -5740, -4345)), 1, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0310 : BasePool := (.node gPool6p37_pool37_part_0308
    gPool6p37_pool37_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0311 : BasePool := (.leaf ⟨((7735, 2320, -1760), (-1040,
    -2465, -7820), (-2720, 7540, -2015)), 1, 0, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0312 : BasePool := (.leaf ⟨((-2015, 7540, -2720), (-7820,
    -2465, -1040), (-1760, 2320, 7735)), 1, 0, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0313 : BasePool := (.node gPool6p37_pool37_part_0311
    gPool6p37_pool37_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0314 : BasePool := (.node gPool6p37_pool37_part_0310
    gPool6p37_pool37_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0315 : BasePool := (.node gPool6p37_pool37_part_0307
    gPool6p37_pool37_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0316 : BasePool := (.node gPool6p37_pool37_part_0300
    gPool6p37_pool37_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0317 : BasePool := (.node gPool6p37_pool37_part_0285
    gPool6p37_pool37_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0318 : BasePool := (.leaf ⟨((-6665, 2360, -4280), (680,
    7615, 3140),
    (4840, 2180, -6335)), 3, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0319 : BasePool := (.leaf ⟨((4865, -140, 6680), (-6580,
    -1535, 4760), (1160,
    -8120, -1015)), 3, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0320 : BasePool := (.node gPool6p37_pool37_part_0318
    gPool6p37_pool37_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0321 : BasePool := (.leaf ⟨((7875, 1650, 1890), (-1110,
    7875, -2250),
    (-2250, 1890, 7725)), 0, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0322 : BasePool := (.leaf ⟨((-6185, 160, -5480), (-5120,
    2785, 5860), (1960,
    7780, -1985)), 1, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0323 : BasePool := (.node gPool6p37_pool37_part_0321
    gPool6p37_pool37_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0324 : BasePool := (.node gPool6p37_pool37_part_0320
    gPool6p37_pool37_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0325 : BasePool := (.leaf ⟨((-5085, 2610, -5970), (-2082,
    6525,
    4626), (6174, 4350, -3357)), 0, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0326 : BasePool := (.leaf ⟨((5085, 6510, 270), (6462,
    -4995,
    -1266),
    (-834, 990, -8163)), 0, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0327 : BasePool := (.node gPool6p37_pool37_part_0325
    gPool6p37_pool37_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0328 : BasePool := (.leaf ⟨((-2465, -4640, -6380),
    (-6880,
    4535,
    -640), (3860, 5120, -5215)), 1, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0329 : BasePool := (.leaf ⟨((4345, 1540, -6860), (6860,
    -2695, 3740),
    (-1540, -7660, -2695)), 1, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0330 : BasePool := (.node gPool6p37_pool37_part_0328
    gPool6p37_pool37_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0331 : BasePool := (.node gPool6p37_pool37_part_0327
    gPool6p37_pool37_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0332 : BasePool := (.node gPool6p37_pool37_part_0324
    gPool6p37_pool37_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0333 : BasePool := (.leaf ⟨((6815, -580, 4640),
    (1340, -7615, -2920), (4480, 3160, -6185)), 1, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0334 : BasePool := (.leaf ⟨((1015, 5800, -5800),
    (8200, -575, 860), (200, -5860, -5825)), 2, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0335 : BasePool := (.node gPool6p37_pool37_part_0333
    gPool6p37_pool37_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0336 : BasePool := (.leaf ⟨((-4735, -6280,
    -2540), (-5960, 5335, -2080), (3220, 640, -7585)), 2, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0337 : BasePool := (.leaf ⟨((1735, 5300, 6100),
    (7900, -2425, -140), (1700, 5860, -5575)), 3, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0338 : BasePool := (.node gPool6p37_pool37_part_0336
    gPool6p37_pool37_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0339 : BasePool := (.node gPool6p37_pool37_part_0335
    gPool6p37_pool37_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0340 : BasePool := (.leaf ⟨((1971,
    2190, -7722), (270, -7965, -2190), (-8022, 270, -1971)), 0, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0341 : BasePool := (.leaf ⟨((7389, 2730,
    -2502), (90, -5715, -5970), (-3702, 5310, -5139)), 0, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0342 : BasePool := (.node gPool6p37_pool37_part_0340
    gPool6p37_pool37_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0343 : BasePool := (.leaf ⟨((-7827,
    -2610, 486), (-2286, 7395, 2898), (-1350, 2610, -7725)), 0, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0344 : BasePool := (.leaf ⟨((-5235, -6390,
    -270), (2502, -1725, -7686), (5886, -4950, 3027)), 0, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0345 : BasePool := (.node gPool6p37_pool37_part_0343
    gPool6p37_pool37_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0346 : BasePool := (.node gPool6p37_pool37_part_0342
    gPool6p37_pool37_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0347 : BasePool := (.node gPool6p37_pool37_part_0339
    gPool6p37_pool37_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0348 : BasePool := (.node gPool6p37_pool37_part_0332
    gPool6p37_pool37_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0349 : BasePool := (.leaf ⟨((-1971, -8022, 270), (-7722,
    1971, 2190), (-2190, 270, -7965)), 0, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0350 : BasePool := (.leaf ⟨((-7395, 2610, -2610), (3006,
    867, -7650), (-2142, -7794, -1725)), 0, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0351 : BasePool := (.node gPool6p37_pool37_part_0349
    gPool6p37_pool37_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0352 : BasePool := (.leaf ⟨((2205, -3906, 6942), (6510,
    -3267, -3906), (4590, 6510, 2205)), 0, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0353 : BasePool := (.leaf ⟨((-3885, 4590, -5670), (4590,
    6531, 2142), (5670, -2142, -5619)), 0, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0354 : BasePool := (.node gPool6p37_pool37_part_0352
    gPool6p37_pool37_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0355 : BasePool := (.node gPool6p37_pool37_part_0351
    gPool6p37_pool37_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0356 : BasePool := (.leaf ⟨((8263, -116, -140), (116,
    -1537,
    8120), (-140, -8120, -1535)), 1, 1, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0357 : BasePool := (.leaf ⟨((127, 7636, 3160), (-8236,
    377,
    -580), (-680, -3140, 7615)), 1, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0358 : BasePool := (.node gPool6p37_pool37_part_0356
    gPool6p37_pool37_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0359 : BasePool := (.leaf ⟨((-4831, -5008, 4460), (3520,
    2785, 6940), (-5708, 5956, 505)), 1, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0360 : BasePool := (.leaf ⟨((479, 7472, 3500), (7840,
    -1505,
    2140), (2572, 3196, -7175)), 1, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0361 : BasePool := (.node gPool6p37_pool37_part_0359
    gPool6p37_pool37_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0362 : BasePool := (.node gPool6p37_pool37_part_0358
    gPool6p37_pool37_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0363 : BasePool := (.node gPool6p37_pool37_part_0355
    gPool6p37_pool37_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0364 : BasePool := (.leaf ⟨((511, 8248, -140), (-4280,
    385,
    7060), (7052, -364, 4295)), 1, 1, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0365 : BasePool := (.leaf ⟨((3871, -6272, -3740), (4400,
    -1375, 6860), (-5828, -5204, 2695)), 1, 1, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0366 : BasePool := (.node gPool6p37_pool37_part_0364
    gPool6p37_pool37_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0367 : BasePool := (.leaf ⟨((7351, 3760, -368), (-3632,
    7255, 1576), (1040, -1240, 8105)), 1, 3, 1,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0368 : BasePool := (.leaf ⟨((-2335, -3760, 6980), (1856,
    6815, 4292), (-7708, 2780, -1081)), 1, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0369 : BasePool := (.node gPool6p37_pool37_part_0367
    gPool6p37_pool37_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0370 : BasePool := (.node gPool6p37_pool37_part_0366
    gPool6p37_pool37_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0371 : BasePool := (.leaf ⟨((-1375, 4640, -6700), (7216,
    -2465, -3188), (-3788, -6380, -3641)), 1,
    3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0372 : BasePool := (.leaf ⟨((7679, 3020, -472), (-2828,
    6535, -4196), (-1160, 4060, 7105)), 1, 3, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0373 : BasePool := (.node gPool6p37_pool37_part_0371
    gPool6p37_pool37_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0374 : BasePool := (.leaf ⟨((319, 2020, 8008), (1508,
    7865,
    -2044), (-8120, 1540, -65)), 1, 3, 14,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0375 : BasePool := (.leaf ⟨((1193, -4024, -7120), (7624,
    -2057, 2440), (-2960, -6920, 3415)), 1, 4, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0376 : BasePool := (.node gPool6p37_pool37_part_0374
    gPool6p37_pool37_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0377 : BasePool := (.node gPool6p37_pool37_part_0373
    gPool6p37_pool37_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0378 : BasePool := (.node gPool6p37_pool37_part_0370
    gPool6p37_pool37_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0379 : BasePool := (.node gPool6p37_pool37_part_0363
    gPool6p37_pool37_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0380 : BasePool := (.node gPool6p37_pool37_part_0348
    gPool6p37_pool37_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0381 : BasePool := (.node gPool6p37_pool37_part_0317
    gPool6p37_pool37_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0382 : BasePool := (.leaf ⟨((1015, 5080, -6440), (7192,
    2569, 3160), (3944, -5992, -4105)), 1, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0383 : BasePool := (.leaf ⟨((-4193, 5824, -4100), (-7024,
    -2593, 3500), (1180, 5260, 6265)), 1, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0384 : BasePool := (.node gPool6p37_pool37_part_0382
    gPool6p37_pool37_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0385 : BasePool := (.leaf ⟨((-4985, -2876, 5932),
    (-1660, 7745, 2360), (-6380, 232, -5249)), 1, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0386 : BasePool := (.leaf ⟨((-5825, -4568, 3676), (-5800,
    5249, -2668), (-860, -4460, -6905)), 1, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0387 : BasePool := (.node gPool6p37_pool37_part_0385
    gPool6p37_pool37_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0388 : BasePool := (.node gPool6p37_pool37_part_0384
    gPool6p37_pool37_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0389 : BasePool := (.leaf ⟨((-1505, -4004,
    7072), (-8060, -185, -1820), (1040, -7228, -3871)), 1, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0390 : BasePool := (.leaf ⟨((-7295, -1172,
    -3704), (3860, -3079, -6628), (-440, -7580, 3265)), 1, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0391 : BasePool := (.node gPool6p37_pool37_part_0389
    gPool6p37_pool37_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0392 : BasePool := (.leaf ⟨((-7615,
    -2104, -2428), (2360, 575, -7900), (2180, -7972, 71)), 1, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0393 : BasePool := (.leaf ⟨((2815, -7640,
    1420), (7160, 3137, 2684), (-3020, 316, 7687)), 1, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0394 : BasePool := (.node gPool6p37_pool37_part_0392
    gPool6p37_pool37_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0395 : BasePool := (.node gPool6p37_pool37_part_0391
    gPool6p37_pool37_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0396 : BasePool := (.node gPool6p37_pool37_part_0388
    gPool6p37_pool37_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0397 : BasePool := (.leaf ⟨((8063, 1784, 340), (-1816,
    7937,
    1420), (-20, -1460, 8135)), 2, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0398 : BasePool := (.leaf ⟨((3233,
    -6880, 3244), (-2320, 2465, 7540), (-7244, -3860, -967)), 2, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0399 : BasePool := (.node gPool6p37_pool37_part_0397
    gPool6p37_pool37_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0400 : BasePool := (.leaf ⟨((-2345, -1160, -7840),
    (-7816,
    -1015, 2488), (-1312, 8120, -809)), 2, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0401 : BasePool := (.leaf ⟨((-8071, 1340, -1172), (28,
    -5345, -6304), (-1780, -6160, 5215)), 2, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0402 : BasePool := (.node gPool6p37_pool37_part_0400
    gPool6p37_pool37_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0403 : BasePool := (.node gPool6p37_pool37_part_0399
    gPool6p37_pool37_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0404 : BasePool := (.leaf ⟨((5975, 5576, -1232), (-3640,
    2345, -7040), (-4400, 5632, 4151)), 2, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0405 : BasePool := (.leaf ⟨((-1351, -7868, -2140),
    (-1180,
    2335, -7840), (8068, -976, -1505)), 3, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0406 : BasePool := (.node gPool6p37_pool37_part_0404
    gPool6p37_pool37_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0407 : BasePool := (.leaf ⟨((575, 8200, 860), (-1208,
    -769,
    8140), (8156, -692, 1145)), 3, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0408 : BasePool := (.leaf ⟨((4031, 580, -7192), (-892,
    -8135, -1156), (-7160, 1340, -3905)), 3, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0409 : BasePool := (.node gPool6p37_pool37_part_0407
    gPool6p37_pool37_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0410 : BasePool := (.node gPool6p37_pool37_part_0406
    gPool6p37_pool37_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0411 : BasePool := (.node gPool6p37_pool37_part_0403
    gPool6p37_pool37_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0412 : BasePool := (.node gPool6p37_pool37_part_0396
    gPool6p37_pool37_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0413 : BasePool := (.leaf ⟨((-6185, -5440, -680), (2176,
    -1495, -7832), (5032, -6040,
    2551)), 3, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0414 : BasePool := (.leaf ⟨((2593, 3500, 7024), (-5260,
    6265, -1180), (-5824, -4100,
    4193)), 3, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0415 : BasePool := (.node gPool6p37_pool37_part_0413
    gPool6p37_pool37_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0416 : BasePool := (.leaf ⟨((-6401, -1000, -5132),
    (-5032,
    -1025, 6476), (-1420,
    8140, 185)), 3, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0417 : BasePool := (.leaf ⟨((-8225, 140, -800), (-556,
    -6905, 4508), (-592, 4540,
    6881)), 3, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0418 : BasePool := (.node gPool6p37_pool37_part_0416
    gPool6p37_pool37_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0419 : BasePool := (.node gPool6p37_pool37_part_0415
    gPool6p37_pool37_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0420 : BasePool := (.leaf ⟨((-1823, -640, -8036), (3280,
    -7585, -140),
    (-7364, -3220, 1927)), 3, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0421 : BasePool := (.leaf ⟨((6665, 4840, 680), (-4456,
    5545,
    4208), (2008,
    -3760, 7081)), 3, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0422 : BasePool := (.node gPool6p37_pool37_part_0420
    gPool6p37_pool37_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0423 : BasePool := (.leaf ⟨((4345, 6860, 1540), (4564,
    -1375, -6752),
    (-5348, 4400, -4511)), 3, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0424 : BasePool := (.leaf ⟨((7873, 1736, -1820), (-1736,
    -577, -8060),
    (-1820, 8060, -185)), 3, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0425 : BasePool := (.node gPool6p37_pool37_part_0423
    gPool6p37_pool37_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0426 : BasePool := (.node gPool6p37_pool37_part_0422
    gPool6p37_pool37_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0427 : BasePool := (.node gPool6p37_pool37_part_0419
    gPool6p37_pool37_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0428 : BasePool := (.leaf ⟨((5303, 496, 6320), (5104,
    4553, -4640), (-3760, 6880, 2615)), 3, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0429 : BasePool := (.leaf ⟨((-1567, -7844, -2080),
    (-7556,
    2183, -2540), (2960, 1420, -7585)), 3, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0430 : BasePool := (.node gPool6p37_pool37_part_0428
    gPool6p37_pool37_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0431 : BasePool := (.leaf ⟨((-3655, -7004, -2428),
    (-4540, 4255, -5440), (5860, -1072, -5729)), 3, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0432 : BasePool := (.leaf ⟨((1235, 7790, 2470), (-5054,
    -1235, 6422), (6422, -2470, 4579)), 2, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0433 : BasePool := (.node gPool6p37_pool37_part_0431
    gPool6p37_pool37_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0434 : BasePool := (.node gPool6p37_pool37_part_0430
    gPool6p37_pool37_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0435 : BasePool := (.leaf ⟨((-4865, -4120,
    5260), (-5960, -265, -5720), (3020, -7160, -2815)), 3, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0436 : BasePool := (.leaf ⟨((3625, -5800,
    -4640), (-7192, -4031, -580), (-1856, 4292, -6815)), 3, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0437 : BasePool := (.node gPool6p37_pool37_part_0435
    gPool6p37_pool37_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0438 : BasePool := (.leaf ⟨((2205,
    -7290, -3210), (-7962, -2115, -666), (-234, 3270, -7587)), 0, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0439 : BasePool := (.leaf ⟨((-2465,
    -7540, 2320), (-5524, 3385, 5132), (-5632, -20, -6049)), 3, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0440 : BasePool := (.node gPool6p37_pool37_part_0438
    gPool6p37_pool37_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0441 : BasePool := (.node gPool6p37_pool37_part_0437
    gPool6p37_pool37_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0442 : BasePool := (.node gPool6p37_pool37_part_0434
    gPool6p37_pool37_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0443 : BasePool := (.node gPool6p37_pool37_part_0427
    gPool6p37_pool37_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0444 : BasePool := (.node gPool6p37_pool37_part_0412
    gPool6p37_pool37_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0445 : BasePool := (.leaf ⟨((5945, 4060, -4060), (-4060,
    7105, 1160), (4060, 1160, 7105)),
    3, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0446 : BasePool := (.leaf ⟨((1337, -1484, -8020), (4084,
    -6913, 1960), (-7060, -4280, -385)), 3, 1,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0447 : BasePool := (.node gPool6p37_pool37_part_0445
    gPool6p37_pool37_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0448 : BasePool := (.leaf ⟨((1805, -7942, -1406), (2090,
    -931, 7942), (-7790, -2090, 1805)), 2,
    5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0449 : BasePool := (.leaf ⟨((-7175, 140, -4100), (-2140,
    -7175, 3500), (-3500, 4100, 6265)), 3, 0, 2,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0450 : BasePool := (.node gPool6p37_pool37_part_0448
    gPool6p37_pool37_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0451 : BasePool := (.node gPool6p37_pool37_part_0447
    gPool6p37_pool37_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0452 : BasePool := (.leaf ⟨((-7337, -3016, 2320), (-3016,
    1537, -7540), (2320, -7540,
    -2465)), 3, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0453 : BasePool := (.leaf ⟨((3265, -1700, -7400), (-4900,
    -6625, -640), (-5800, 4640,
    -3625)), 1, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0454 : BasePool := (.node gPool6p37_pool37_part_0452
    gPool6p37_pool37_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0455 : BasePool := (.leaf ⟨((65, -3640, 7420), (-280,
    7415,
    3640), (-8260, -280,
    -65)), 2, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0456 : BasePool := (.leaf ⟨((-5235, -1530, 6210), (-270,
    -7965, -2190), (6390, -1590,
    4995)), 0, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0457 : BasePool := (.node gPool6p37_pool37_part_0455
    gPool6p37_pool37_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0458 : BasePool := (.node gPool6p37_pool37_part_0454
    gPool6p37_pool37_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0459 : BasePool := (.node gPool6p37_pool37_part_0451
    gPool6p37_pool37_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0460 : BasePool := (.leaf ⟨((4995, 1590, -6390), (2190,
    -7965,
    -270), (-6210, -1530, -5235)), 0, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0461 : BasePool := (.leaf ⟨((2835, 6510, 4230), (-4890,
    4995,
    -4410), (-6030, -990, 5565)), 0, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0462 : BasePool := (.node gPool6p37_pool37_part_0460
    gPool6p37_pool37_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0463 : BasePool := (.leaf ⟨((5453, -3610, -5054), (-3610,
    -7315, 1330), (-5054, 1330, -6403)), 2, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0464 : BasePool := (.leaf ⟨((3335, -7420, 1460), (7540,
    3385,
    -20), (-580, 1340, 8135)), 1, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0465 : BasePool := (.node gPool6p37_pool37_part_0463
    gPool6p37_pool37_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0466 : BasePool := (.node gPool6p37_pool37_part_0462
    gPool6p37_pool37_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0467 : BasePool := (.leaf ⟨((99, -5370, 6282), (-3510,
    -5715, -4830), (7482, -2610, -2349)), 0, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0468 : BasePool := (.leaf ⟨((3405, -1890, -7290), (-2862,
    -7725, 666), (-6966, 2250, -3837)), 0, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0469 : BasePool := (.node gPool6p37_pool37_part_0467
    gPool6p37_pool37_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0470 : BasePool := (.leaf ⟨((6185, 5120, -1960),
    (4288, -6359, -3080), (-3416, 1288, -7415)), 1, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0471 : BasePool := (.leaf ⟨((6535, 1540, -4820),
    (4060, 3103, 6496), (3020, -7504, 1697)), 1, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0472 : BasePool := (.node gPool6p37_pool37_part_0470
    gPool6p37_pool37_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0473 : BasePool := (.node gPool6p37_pool37_part_0469
    gPool6p37_pool37_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0474 : BasePool := (.node gPool6p37_pool37_part_0466
    gPool6p37_pool37_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0475 : BasePool := (.node gPool6p37_pool37_part_0459
    gPool6p37_pool37_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0476 : BasePool := (.leaf ⟨((-2785, 7424, -2332), (-7760,
    -2465, 1420), (580, 2668, 7801)), 1, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0477 : BasePool := (.leaf ⟨((2209, 4012, -6880), (-1100,
    7225, 3860), (7888, -116, 2465)), 2, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0478 : BasePool := (.node gPool6p37_pool37_part_0476
    gPool6p37_pool37_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0479 : BasePool := (.leaf ⟨((-1607, -7580, 2876), (6980,
    -2785, -3440), (4124, 1760, 6943)), 2, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0480 : BasePool := (.leaf ⟨((-1505, 7556, 2992), (-4060,
    -3335, 6380), (7040, -308, 4319)), 3, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0481 : BasePool := (.node gPool6p37_pool37_part_0479
    gPool6p37_pool37_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0482 : BasePool := (.node gPool6p37_pool37_part_0478
    gPool6p37_pool37_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0483 : BasePool := (.leaf ⟨((2115, 1590, -7830), (6990,
    3555, 2610), (3870, -7290, -435)), 0, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0484 : BasePool := (.leaf ⟨((3629, 5510, -4978), (-4522,
    -2755, -6346), (-5890, 5510, 1805)), 1, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0485 : BasePool := (.node gPool6p37_pool37_part_0483
    gPool6p37_pool37_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0486 : BasePool := (.leaf ⟨((4883, 6650, -494), (2470,
    -1235, 7790), (6194, -4750, -2717)), 2, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0487 : BasePool := (.leaf ⟨((6973, 2090, -3914), (-2470,
    7885, -190), (3686, 1330, 7277)), 3, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0488 : BasePool := (.node gPool6p37_pool37_part_0486
    gPool6p37_pool37_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0489 : BasePool := (.node gPool6p37_pool37_part_0485
    gPool6p37_pool37_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0490 : BasePool := (.node gPool6p37_pool37_part_0482
    gPool6p37_pool37_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0491 : BasePool := (.leaf ⟨((-2755, 190, 7790), (-7714,
    -1235, -2698), (1102, -8170, 589)),
    3, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0492 : BasePool := (.leaf ⟨((1975, 7360, 3200), (-7360,
    2975, -2300), (-3200, -2300, 7265)), 2, 0,
    16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0493 : BasePool := (.node gPool6p37_pool37_part_0491
    gPool6p37_pool37_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0494 : BasePool := (.leaf ⟨((-2465, -2320, 7540), (-1040,
    -7735, -2720), (7820, -1760, 2015)),
    3, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0495 : BasePool := (.leaf ⟨((4225, 6700, 2360), (-6100,
    2015, 5200), (3640, -4400, 5975)), 2, 0,
    8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0496 : BasePool := (.node gPool6p37_pool37_part_0494
    gPool6p37_pool37_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0497 : BasePool := (.node gPool6p37_pool37_part_0493
    gPool6p37_pool37_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0498 : BasePool := (.leaf ⟨((-6335, -1540, 5080), (-5180,
    65, -6440), (1160, -8120,
    -1015)), 3, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0499 : BasePool := (.leaf ⟨((-4255, 5060, -4960), (-4540,
    2495, 6440), (5440, 6040,
    1495)), 1, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0500 : BasePool := (.node gPool6p37_pool37_part_0498
    gPool6p37_pool37_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0501 : BasePool := (.leaf ⟨((-4705, -3760, 5660), (3440,
    -7255, -1960), (5860,
    1240, 5695)), 1, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0502 : BasePool := (.leaf ⟨((-3625, -7360, -1000), (4640,
    -1375, -6700), (5800,
    -3500, 4735)), 1, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0503 : BasePool := (.node gPool6p37_pool37_part_0501
    gPool6p37_pool37_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0504 : BasePool := (.node gPool6p37_pool37_part_0500
    gPool6p37_pool37_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0505 : BasePool := (.node gPool6p37_pool37_part_0497
    gPool6p37_pool37_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0506 : BasePool := (.node gPool6p37_pool37_part_0490
    gPool6p37_pool37_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0507 : BasePool := (.node gPool6p37_pool37_part_0475
    gPool6p37_pool37_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0508 : BasePool := (.node gPool6p37_pool37_part_0444
    gPool6p37_pool37_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0509 : BasePool := (.node gPool6p37_pool37_part_0381
    gPool6p37_pool37_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p37_pool37_part_0510 : BasePool := (.node gPool6p37_pool37_part_0254
    gPool6p37_pool37_part_0509)

/-- Generated certificate root. -/
noncomputable def pool37 : BasePool := gPool6p37_pool37_part_0510

theorem pool37_ok : poolValid 19 29 dirs19 dirs29 pool37 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
