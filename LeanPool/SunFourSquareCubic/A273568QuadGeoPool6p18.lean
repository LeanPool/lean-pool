/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p18 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool18` for the quad geo pool6p18 case. -/
noncomputable abbrev gPool6p18_pool18_part_0000 : BasePool := (.leaf ⟨((-7895, 2048, 1336), (-640,
    -6089, 5552), (2360, 5200, 5975)), 3, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0001 : BasePool := (.leaf ⟨((2015, -2348, 7664), (-7820,
    -2311,
    1348), (1760, -7580, -2785)), 3, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0002 : BasePool := (.node gPool6p18_pool18_part_0000
    gPool6p18_pool18_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0003 : BasePool := (.leaf ⟨((55, -6208, -5456), (-7360,
    -2519, 2792), (-3760, 4840, -5545)), 3, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0004 : BasePool := (.leaf ⟨((-5975, -1336, -5552), (2360,
    -7895, -640), (-5200, -2048, 6089)), 3, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0005 : BasePool := (.node gPool6p18_pool18_part_0003
    gPool6p18_pool18_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0006 : BasePool := (.node gPool6p18_pool18_part_0002
    gPool6p18_pool18_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0007 : BasePool := (.leaf ⟨((-8135, -724,
    -1268), (1460, -3935, -7120), (20, -7232, 4001)), 3, 6, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0008 : BasePool := (.leaf ⟨((-5335, 3520,
    -5240), (6208, 4169, -3520), (1144, -6208, -5335)), 4, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0009 : BasePool := (.node gPool6p18_pool18_part_0007
    gPool6p18_pool18_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0010 : BasePool := (.leaf ⟨((2615, -80,
    7840), (3248, -7511, -1160), (7136, 3448, -2345)), 4, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0011 : BasePool := (.leaf ⟨((7361, -3752, 220),
    (-280, -65, 8260), (-3748, -7364, -185)), 4, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0012 : BasePool := (.node gPool6p18_pool18_part_0010
    gPool6p18_pool18_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0013 : BasePool := (.node gPool6p18_pool18_part_0009
    gPool6p18_pool18_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0014 : BasePool := (.node gPool6p18_pool18_part_0006
    gPool6p18_pool18_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0015 : BasePool := (.leaf ⟨((5825,
    -200, 5860), (2792, -7169, -3020), (5156, 4108, -4985)), 4, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0016 : BasePool := (.leaf ⟨((7679, 472,
    -3020), (1160, 7105, 4060), (2828, -4196, 6535)), 4, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0017 : BasePool := (.node gPool6p18_pool18_part_0015
    gPool6p18_pool18_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0018 : BasePool := (.leaf ⟨((-7423,
    -3464, -1100), (1336, -4927, 6500), (-3380, 5660, 4985)), 4, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0019 : BasePool := (.leaf ⟨((-7511, 2552,
    -2320), (1400, -2825, -7640), (-3152, -7336, 2135)), 4, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0020 : BasePool := (.node gPool6p18_pool18_part_0018
    gPool6p18_pool18_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0021 : BasePool := (.node gPool6p18_pool18_part_0017
    gPool6p18_pool18_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0022 : BasePool := (.leaf ⟨((5945, 4060, 4060), (3332,
    -7199, 2320), (4676, -32, -6815)), 4, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0023 : BasePool := (.leaf ⟨((-4865,
    -6520, 1460), (-3512, 959, -7420), (5684, -4988, -3335)), 4, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0024 : BasePool := (.node gPool6p18_pool18_part_0022
    gPool6p18_pool18_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0025 : BasePool := (.leaf ⟨((4345, -1540, 6860), (5348,
    -4511, -4400), (4564, 6752, -1375)), 4, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0026 : BasePool := (.leaf ⟨((5249, 5932, -2360), (-6380,
    4985, -1660), (232, 2876, 7745)), 4, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0027 : BasePool := (.node gPool6p18_pool18_part_0025
    gPool6p18_pool18_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0028 : BasePool := (.node gPool6p18_pool18_part_0024
    gPool6p18_pool18_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0029 : BasePool := (.node gPool6p18_pool18_part_0021
    gPool6p18_pool18_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0030 : BasePool := (.node gPool6p18_pool18_part_0014
    gPool6p18_pool18_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0031 : BasePool := (.leaf ⟨((1537, 5516, 5960), (5684,
    -5063, 3220), (5800, 3500, -4735)),
    4, 1, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0032 : BasePool := (.leaf ⟨((-6815, -1120, -4540), (3248,
    4639, -6020), (3364, -6748, -3385)), 4,
    1, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0033 : BasePool := (.node gPool6p18_pool18_part_0031
    gPool6p18_pool18_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0034 : BasePool := (.leaf ⟨((-8023, 1936, -440), (1936,
    7223, -3520), (-440, -3520, -7465)),
    4, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0035 : BasePool := (.leaf ⟨((-1015, -8120, -1160),
    (-7928,
    1271, -1960), (2104, 872, -7945)), 4, 1,
    14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0036 : BasePool := (.node gPool6p18_pool18_part_0034
    gPool6p18_pool18_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0037 : BasePool := (.node gPool6p18_pool18_part_0033
    gPool6p18_pool18_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0038 : BasePool := (.leaf ⟨((-3455, -5740, -4840), (7508,
    -2681, -2180), (-56, -5308,
    6335)), 4, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0039 : BasePool := (.leaf ⟨((-5975, -5200, 2360), (5552,
    -6089, 640), (1336, 2048, 7895)),
    4, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0040 : BasePool := (.node gPool6p18_pool18_part_0038
    gPool6p18_pool18_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0041 : BasePool := (.leaf ⟨((6601, 368, -4960), (4720,
    2135,
    6440), (1568, -7976, 1495)),
    4, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0042 : BasePool := (.leaf ⟨((673, 7664, 3020), (5536,
    1823,
    -5860), (-6100, 2500, -4985)), 4, 1,
    18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0043 : BasePool := (.node gPool6p18_pool18_part_0041
    gPool6p18_pool18_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0044 : BasePool := (.node gPool6p18_pool18_part_0040
    gPool6p18_pool18_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0045 : BasePool := (.node gPool6p18_pool18_part_0037
    gPool6p18_pool18_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0046 : BasePool := (.leaf ⟨((8033, -1856, 580), (-944,
    -1567, 8060), (-1700,
    -7900, -1735)), 4, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0047 : BasePool := (.leaf ⟨((6719, -4808, 220), (1000,
    1025,
    -8140), (4708, 6644,
    1415)), 4, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0048 : BasePool := (.node gPool6p18_pool18_part_0046
    gPool6p18_pool18_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0049 : BasePool := (.leaf ⟨((-4423, -6380, 2836), (-1420,
    -2465, -7760), (6836,
    -4640, 223)), 4, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0050 : BasePool := (.leaf ⟨((-1751, -6520, -4768),
    (-4232,
    -3415, 6224), (-6880, 3760,
    -2615)), 4, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0051 : BasePool := (.node gPool6p18_pool18_part_0049
    gPool6p18_pool18_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0052 : BasePool := (.node gPool6p18_pool18_part_0048
    gPool6p18_pool18_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0053 : BasePool := (.leaf ⟨((-3335, -7540, -580), (6964,
    -2815, -3448),
    (2948, -1880, 7489)), 4, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0054 : BasePool := (.leaf ⟨((-5215, -3860, -5120),
    (-3316,
    -4025, 6412),
    (-5488, 6100, 991)), 4, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0055 : BasePool := (.node gPool6p18_pool18_part_0053
    gPool6p18_pool18_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0056 : BasePool := (.leaf ⟨((8063, -680, 1684), (1000,
    -4735, -6700),
    (1516, 6740, -4537)), 4, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0057 : BasePool := (.leaf ⟨((7609, -3220, 212), (-3188,
    -7585, -784), (500,
    640, -8225)), 4, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0058 : BasePool := (.node gPool6p18_pool18_part_0056
    gPool6p18_pool18_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0059 : BasePool := (.node gPool6p18_pool18_part_0055
    gPool6p18_pool18_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0060 : BasePool := (.node gPool6p18_pool18_part_0052
    gPool6p18_pool18_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0061 : BasePool := (.node gPool6p18_pool18_part_0045
    gPool6p18_pool18_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0062 : BasePool := (.node gPool6p18_pool18_part_0030
    gPool6p18_pool18_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0063 : BasePool := (.leaf ⟨((-4105, -6440,
    3160), (-3944, -1015, -7192), (5992, -5080, -2569)), 4, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0064 : BasePool := (.leaf ⟨((385, 5240, 6380),
    (-8216, -385, 812), (812, -6380, 5191)), 4, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0065 : BasePool := (.node gPool6p18_pool18_part_0063
    gPool6p18_pool18_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0066 : BasePool := (.leaf ⟨((-6209, -5080, 1988),
    (-5288, 4865, -4084), (1340, -4340, -6905)), 4, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0067 : BasePool := (.leaf ⟨((-7777, 1540, -2336),
    (-2020, -7865, 1540), (-1936, 2020, 7777)), 4, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0068 : BasePool := (.node gPool6p18_pool18_part_0066
    gPool6p18_pool18_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0069 : BasePool := (.node gPool6p18_pool18_part_0065
    gPool6p18_pool18_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0070 : BasePool := (.leaf ⟨((-5951,
    -3940, -4168), (5732, -4295, -4124), (-200, -5860, 5825)), 4, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0071 : BasePool := (.leaf ⟨((7895,
    2440, 160), (-904, 3415, -7472), (-2272, 7120, 3529)), 4, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0072 : BasePool := (.node gPool6p18_pool18_part_0070
    gPool6p18_pool18_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0073 : BasePool := (.leaf ⟨((-7801,
    1420, 2332), (-2668, -2465, -7424), (-580, -7760, 2785)), 4, 2, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0074 : BasePool := (.leaf ⟨((3199, 1160,
    7532), (4168, -7105, -676), (6380, 4060, -3335)), 4, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0075 : BasePool := (.node gPool6p18_pool18_part_0073
    gPool6p18_pool18_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0076 : BasePool := (.node gPool6p18_pool18_part_0072
    gPool6p18_pool18_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0077 : BasePool := (.node gPool6p18_pool18_part_0069
    gPool6p18_pool18_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0078 : BasePool := (.leaf ⟨((-7585, 640, 3220), (-784,
    -8225, -212), (3188, -500, 7609)), 4, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0079 : BasePool := (.leaf ⟨((6719,
    1000, 4708), (-4808, 1025, 6644), (220, -8140, 1415)), 4, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0080 : BasePool := (.node gPool6p18_pool18_part_0078
    gPool6p18_pool18_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0081 : BasePool := (.leaf ⟨((6391,
    5240, -88), (-1288, 1705, 7984), (5080, -6160, 2135)), 4, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0082 : BasePool := (.leaf ⟨((8225, -140,
    -800), (724, -2425, 7868), (-368, -7900, -2401)), 4, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0083 : BasePool := (.node gPool6p18_pool18_part_0081
    gPool6p18_pool18_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0084 : BasePool := (.node gPool6p18_pool18_part_0080
    gPool6p18_pool18_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0085 : BasePool := (.leaf ⟨((7801, -580, -2668), (2332,
    -2785, 7424), (-1420, -7760, -2465)), 4, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0086 : BasePool := (.leaf ⟨((-5345, -3760, 5060), (-2624,
    -4705, -6268), (5732, -5660, 1849)), 4, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0087 : BasePool := (.node gPool6p18_pool18_part_0085
    gPool6p18_pool18_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0088 : BasePool := (.leaf ⟨((3265, 440, 7580), (-3704,
    7295,
    1172), (-6628, -3860, 3079)), 4, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0089 : BasePool := (.leaf ⟨((641, -680, 8212), (-6712,
    4735,
    916), (-4780, -6740, -185)), 4, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0090 : BasePool := (.node gPool6p18_pool18_part_0088
    gPool6p18_pool18_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0091 : BasePool := (.node gPool6p18_pool18_part_0087
    gPool6p18_pool18_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0092 : BasePool := (.node gPool6p18_pool18_part_0084
    gPool6p18_pool18_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0093 : BasePool := (.node gPool6p18_pool18_part_0077
    gPool6p18_pool18_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0094 : BasePool := (.leaf ⟨((673, 6740, 4736), (-8140,
    -185,
    1420), (1264, -4780, 6623)), 4, 3, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0095 : BasePool := (.leaf ⟨((6335, 4840, -2180), (56,
    -3455,
    -7508), (-5308, 5740, -2681)), 4, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0096 : BasePool := (.node gPool6p18_pool18_part_0094
    gPool6p18_pool18_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0097 : BasePool := (.leaf ⟨((7841, 2260, 1312), (2612,
    -6905, -3716), (80, 3940, -7265)), 4, 3, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0098 : BasePool := (.leaf ⟨((2785, -4540, 6320), (6556,
    4985, 692), (-4192, 4780, 5281)), 4, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0099 : BasePool := (.node gPool6p18_pool18_part_0097
    gPool6p18_pool18_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0100 : BasePool := (.node gPool6p18_pool18_part_0096
    gPool6p18_pool18_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0101 : BasePool := (.leaf ⟨((7585, 2540, -2080), (-2444,
    7865, 692), (2192, -20, 7969)), 4, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0102 : BasePool := (.leaf ⟨((-6217, 5440, 256), (5440,
    6185,
    680), (256, 680, -8233)), 4, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0103 : BasePool := (.node gPool6p18_pool18_part_0101
    gPool6p18_pool18_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0104 : BasePool := (.leaf ⟨((-319, 4060, 7192), (-6692,
    -4345, 2156), (4840, -5740, 3455)), 4, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0105 : BasePool := (.leaf ⟨((4417, 5960, 3644), (-6680,
    4865, 140), (-2044, -3020, 7417)), 4, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0106 : BasePool := (.node gPool6p18_pool18_part_0104
    gPool6p18_pool18_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0107 : BasePool := (.node gPool6p18_pool18_part_0103
    gPool6p18_pool18_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0108 : BasePool := (.node gPool6p18_pool18_part_0100
    gPool6p18_pool18_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0109 : BasePool := (.leaf ⟨((-6497, -220, -5104), (5060,
    -1415, -6380), (-704, -8140, 1247)), 4, 3,
    18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0110 : BasePool := (.leaf ⟨((-1439, -6880, -4348), (5648,
    2335, -5564), (5860, -3940, 4295)), 4, 3, 19,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0111 : BasePool := (.node gPool6p18_pool18_part_0109
    gPool6p18_pool18_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0112 : BasePool := (.leaf ⟨((-7865, 20, 2540), (692,
    7969,
    2080), (-2444, 2192, -7585)), 4, 4, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0113 : BasePool := (.leaf ⟨((599, -3632, -7400), (-8240,
    -55, -640), (232, 7424, -3625)), 4, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0114 : BasePool := (.node gPool6p18_pool18_part_0112
    gPool6p18_pool18_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0115 : BasePool := (.node gPool6p18_pool18_part_0111
    gPool6p18_pool18_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0116 : BasePool := (.leaf ⟨((4639, 3248, 6020), (-1120,
    -6815, 4540), (6748, -3364, -3385)), 4, 4,
    6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0117 : BasePool := (.leaf ⟨((-4865, -6580, 1160), (-5428,
    4729, 4060), (-3896, 1628, -7105)), 4, 4, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0118 : BasePool := (.node gPool6p18_pool18_part_0116
    gPool6p18_pool18_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0119 : BasePool := (.leaf ⟨((5879, 328, 5800), (4280,
    5335,
    -4640), (-3928, 6304, 3625)), 4, 4, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0120 : BasePool := (.leaf ⟨((-7519, 2092, -2720), (3380,
    3385, -6740), (-592, -7244, -3935)), 4, 4, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0121 : BasePool := (.node gPool6p18_pool18_part_0119
    gPool6p18_pool18_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0122 : BasePool := (.node gPool6p18_pool18_part_0118
    gPool6p18_pool18_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0123 : BasePool := (.node gPool6p18_pool18_part_0115
    gPool6p18_pool18_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0124 : BasePool := (.node gPool6p18_pool18_part_0108
    gPool6p18_pool18_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0125 : BasePool := (.node gPool6p18_pool18_part_0093
    gPool6p18_pool18_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0126 : BasePool := (.node gPool6p18_pool18_part_0062
    gPool6p18_pool18_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0127 : BasePool := (.leaf ⟨((7801, 1532, -2260), (580,
    -7615, -3160), (-2668, 2824, -7295)), 4, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0128 : BasePool := (.leaf ⟨((-7105, 3640, 2140), (-2552,
    -7039, 3500), (3364, 2348, 7175)), 4, 4, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0129 : BasePool := (.node gPool6p18_pool18_part_0127
    gPool6p18_pool18_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0130 : BasePool := (.leaf ⟨((-5855, 3968, -4276),
    (3760, 7199, 1532), (4460, -860, -6905)), 4, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0131 : BasePool := (.leaf ⟨((6905, -4172, -1796), (-140,
    3071, -7672), (4540, 6440, 2495)), 4, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0132 : BasePool := (.node gPool6p18_pool18_part_0130
    gPool6p18_pool18_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0133 : BasePool := (.node gPool6p18_pool18_part_0129
    gPool6p18_pool18_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0134 : BasePool := (.leaf ⟨((1985, 1960, 7780),
    (-1400, -7807, 2324), (7900, -1876, -1543)), 4, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0135 : BasePool := (.leaf ⟨((7865, -2540, -20), (20,
    127, -8264), (2540, 7864, 127)), 4, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0136 : BasePool := (.node gPool6p18_pool18_part_0134
    gPool6p18_pool18_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0137 : BasePool := (.leaf ⟨((-3655, -7148, -1964), (7060,
    -2689, -3352), (2260, -3160, 7295)), 4, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0138 : BasePool := (.leaf ⟨((-1735, -3380, -7340),
    (-5300,
    6143, -1576), (6100, 4376, -3457)), 4, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0139 : BasePool := (.node gPool6p18_pool18_part_0137
    gPool6p18_pool18_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0140 : BasePool := (.node gPool6p18_pool18_part_0136
    gPool6p18_pool18_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0141 : BasePool := (.node gPool6p18_pool18_part_0133
    gPool6p18_pool18_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0142 : BasePool := (.leaf ⟨((3335,
    -1460, 7420), (6380, 4897, -1904), (-4060, 6496, 3103)), 4, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0143 : BasePool := (.leaf ⟨((4225, 2132,
    6776), (6100, 2951, -4732), (-3640, 7420, -65)), 4, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0144 : BasePool := (.node gPool6p18_pool18_part_0142
    gPool6p18_pool18_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0145 : BasePool := (.leaf ⟨((-6535, 2932,
    -4124), (20, 6751, 4768), (5060, 3760, -5345)), 4, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0146 : BasePool := (.leaf ⟨((-4025, 2564, -6748),
    (-3140, 6335, 4280), (6500, 4648, -2111)), 4, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0147 : BasePool := (.node gPool6p18_pool18_part_0145
    gPool6p18_pool18_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0148 : BasePool := (.node gPool6p18_pool18_part_0144
    gPool6p18_pool18_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0149 : BasePool := (.leaf ⟨((-2815,
    -3020, -7160), (-1420, 7687, -2684), (7640, 316, -3137)), 4, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0150 : BasePool := (.leaf ⟨((1015, 4760,
    6680), (5800, 4343, -3976), (-5800, 5176, -2807)), 4, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0151 : BasePool := (.node gPool6p18_pool18_part_0149
    gPool6p18_pool18_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0152 : BasePool := (.leaf ⟨((-2785,
    -4796, -6128), (5860, -5575, 1700), (-5120, -3772, 5279)), 4, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0153 : BasePool := (.leaf ⟨((6535, 20,
    5060), (-4780, -2687, 6184), (1660, -7816, -2113)), 4, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0154 : BasePool := (.node gPool6p18_pool18_part_0152
    gPool6p18_pool18_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0155 : BasePool := (.node gPool6p18_pool18_part_0151
    gPool6p18_pool18_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0156 : BasePool := (.node gPool6p18_pool18_part_0148
    gPool6p18_pool18_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0157 : BasePool := (.node gPool6p18_pool18_part_0141
    gPool6p18_pool18_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0158 : BasePool := (.leaf ⟨((-2465, -3520, -7060), (2320,
    -7393, 2876), (-7540, -1124, 3193)), 4, 5, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0159 : BasePool := (.leaf ⟨((-6335, 1160, 5180), (-4280,
    -5887, -3916), (3140, -5684, 5113)), 4, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0160 : BasePool := (.node gPool6p18_pool18_part_0158
    gPool6p18_pool18_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0161 : BasePool := (.leaf ⟨((6185, 5440, -680), (5440,
    -6217, -256), (-680, -256, -8233)), 4, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0162 : BasePool := (.leaf ⟨((-2815, 1420, -7640), (3020,
    7687, 316), (7160, -2684, -3137)), 4, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0163 : BasePool := (.node gPool6p18_pool18_part_0161
    gPool6p18_pool18_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0164 : BasePool := (.node gPool6p18_pool18_part_0160
    gPool6p18_pool18_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0165 : BasePool := (.leaf ⟨((5695, 5432, -2524), (-1960,
    -1601, -7868), (-5660, 6020, 185)), 4, 5,
    18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0166 : BasePool := (.leaf ⟨((-7295, 3884, -88), (-3860,
    -7225, 1100), (440, 1012, 8191)), 4, 5, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0167 : BasePool := (.node gPool6p18_pool18_part_0165
    gPool6p18_pool18_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0168 : BasePool := (.leaf ⟨((-4255, 1072, -7004), (5440,
    5729, -2428), (4540, -5860, -3655)), 4, 5,
    18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0169 : BasePool := (.leaf ⟨((2335, 7280, 3140), (7840,
    -1633, -2044), (-1180, 3556, -7367)), 4, 5, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0170 : BasePool := (.node gPool6p18_pool18_part_0168
    gPool6p18_pool18_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0171 : BasePool := (.node gPool6p18_pool18_part_0167
    gPool6p18_pool18_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0172 : BasePool := (.node gPool6p18_pool18_part_0164
    gPool6p18_pool18_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0173 : BasePool := (.leaf ⟨((-2015, -6100, -5200), (-500,
    5447, -6196), (8000,
    -1196, -1697)), 4, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0174 : BasePool := (.leaf ⟨((7105, -3364, 2552), (-3740,
    -2695, 6860), (-1960,
    -7052, -3839)), 4, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0175 : BasePool := (.node gPool6p18_pool18_part_0173
    gPool6p18_pool18_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0176 : BasePool := (.leaf ⟨((2135, 5080, 6160), (-7640,
    -553, 3104), (2320,
    -6496, 4553)), 4, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0177 : BasePool := (.leaf ⟨((-7415, 2744, 2408), (-3640,
    -5975, -4400), (280, -5008,
    6569)), 4, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0178 : BasePool := (.node gPool6p18_pool18_part_0176
    gPool6p18_pool18_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0179 : BasePool := (.node gPool6p18_pool18_part_0175
    gPool6p18_pool18_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0180 : BasePool := (.leaf ⟨((-6815, 3248, -3364), (1120,
    -4639, -6748),
    (-4540, -6020, 3385)), 4, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0181 : BasePool := (.leaf ⟨((5345, 4768, -4124), (-3760,
    6751, 2932), (5060,
    -20, 6535)), 4, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0182 : BasePool := (.node gPool6p18_pool18_part_0180
    gPool6p18_pool18_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0183 : BasePool := (.leaf ⟨((7735, -1552, -2464), (2320,
    7511, 2552), (1760,
    -3080, 7465)), 4, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0184 : BasePool := (.leaf ⟨((-7465, 2464, -2552), (-1760,
    -7735, -2320), (-3080,
    -1552, 7511)), 4, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0185 : BasePool := (.node gPool6p18_pool18_part_0183
    gPool6p18_pool18_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0186 : BasePool := (.node gPool6p18_pool18_part_0182
    gPool6p18_pool18_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0187 : BasePool := (.node gPool6p18_pool18_part_0179
    gPool6p18_pool18_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0188 : BasePool := (.node gPool6p18_pool18_part_0172
    gPool6p18_pool18_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0189 : BasePool := (.node gPool6p18_pool18_part_0157
    gPool6p18_pool18_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0190 : BasePool := (.leaf ⟨((-1985, -7972,
    -904), (-3620, 1721, -7228), (7160, -1340, -3905)), 4, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0191 : BasePool := (.leaf ⟨((7175, -2348,
    3364), (-3500, -7039, 2552), (2140, -3640, -7105)), 4, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0192 : BasePool := (.node gPool6p18_pool18_part_0190
    gPool6p18_pool18_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0193 : BasePool := (.leaf ⟨((-2335,
    -3140, -7280), (1180, 7367, -3556), (7840, -2044, -1633)), 4, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0194 : BasePool := (.leaf ⟨((-6815,
    -4480, 1340), (-2320, 1183, -7844), (4060, -6844, -2233)), 4, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0195 : BasePool := (.node gPool6p18_pool18_part_0193
    gPool6p18_pool18_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0196 : BasePool := (.node gPool6p18_pool18_part_0192
    gPool6p18_pool18_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0197 : BasePool := (.leaf ⟨((6815, -2960, -3620), (4640,
    3487, 5884), (-580, -6884, 4537)), 4, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0198 : BasePool := (.leaf ⟨((-6905, 1988, -4084), (-1340,
    6209, 5288), (4340, 5080, -4865)), 4, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0199 : BasePool := (.node gPool6p18_pool18_part_0197
    gPool6p18_pool18_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0200 : BasePool := (.leaf ⟨((3625, -3616, 6488), (4640,
    -4535, -5120), (5800, 5888, 41)), 4, 6, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0201 : BasePool := (.leaf ⟨((4959, 0, -6612), (0, -8265,
    0),
    (-6612, 0, -4959)), 0, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0202 : BasePool := (.node gPool6p18_pool18_part_0200
    gPool6p18_pool18_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0203 : BasePool := (.node gPool6p18_pool18_part_0199
    gPool6p18_pool18_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0204 : BasePool := (.node gPool6p18_pool18_part_0196
    gPool6p18_pool18_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0205 : BasePool := (.leaf ⟨((6525, 4350, 2610), (2610,
    -6525, 4350), (4350, -2610, -6525)), 0, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0206 : BasePool := (.leaf ⟨((-6061, -1102, 5510), (-5510,
    2755, -5510), (-1102, -7714, -2755)), 1, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0207 : BasePool := (.node gPool6p18_pool18_part_0205
    gPool6p18_pool18_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0208 : BasePool := (.leaf ⟨((-6061, -1102, -5510),
    (-5510,
    2755, 5510), (1102, 7714, -2755)), 2, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0209 : BasePool := (.leaf ⟨((5985, 5700, 0), (5700,
    -5985,
    0), (0, 0, -8265)), 0, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0210 : BasePool := (.node gPool6p18_pool18_part_0208
    gPool6p18_pool18_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0211 : BasePool := (.node gPool6p18_pool18_part_0207
    gPool6p18_pool18_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0212 : BasePool := (.leaf ⟨((-5985, 3420, -4560), (3420,
    -3135, -6840), (-4560, -6840, 855)), 0, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0213 : BasePool := (.leaf ⟨((-5985, -4560, -3420),
    (-4560,
    855, 6840), (-3420, 6840, -3135)), 0, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0214 : BasePool := (.node gPool6p18_pool18_part_0212
    gPool6p18_pool18_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0215 : BasePool := (.leaf ⟨((7105, -1160, 4060), (-1160,
    7105, 4060), (-4060, -4060, 5945)), 1, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0216 : BasePool := (.leaf ⟨((3335, -580, 7540), (-4060,
    6815, 2320), (-6380, -4640, 2465)), 2, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0217 : BasePool := (.node gPool6p18_pool18_part_0215
    gPool6p18_pool18_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0218 : BasePool := (.node gPool6p18_pool18_part_0214
    gPool6p18_pool18_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0219 : BasePool := (.node gPool6p18_pool18_part_0211
    gPool6p18_pool18_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0220 : BasePool := (.node gPool6p18_pool18_part_0204
    gPool6p18_pool18_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0221 : BasePool := (.leaf ⟨((-6815, 580, 4640), (4060,
    -3335, 6380), (2320, 7540, 2465)), 2,
    0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0222 : BasePool := (.leaf ⟨((3625, 4640, 5800), (4640,
    3625,
    -5800), (-5800, 5800, -1015)), 3, 0, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0223 : BasePool := (.node gPool6p18_pool18_part_0221
    gPool6p18_pool18_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0224 : BasePool := (.leaf ⟨((6003, -5046, 2610), (4350,
    6525, 2610), (-3654, -522, 7395)), 0, 1, 19,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0225 : BasePool := (.leaf ⟨((6815, 2320, 4060), (4640,
    -2465, -6380), (-580, 7540, -3335)), 4, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0226 : BasePool := (.node gPool6p18_pool18_part_0224
    gPool6p18_pool18_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0227 : BasePool := (.node gPool6p18_pool18_part_0223
    gPool6p18_pool18_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0228 : BasePool := (.leaf ⟨((1827, 4350, 6786), (1914,
    6525,
    -4698), (-7830, 2610, 435)), 0, 2, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0229 : BasePool := (.leaf ⟨((-6815, -4060, -2320), (580,
    3335, -7540), (4640, -6380, -2465)), 4, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0230 : BasePool := (.node gPool6p18_pool18_part_0228
    gPool6p18_pool18_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0231 : BasePool := (.leaf ⟨((7885, -2090, 1330), (1330,
    7315, 3610), (-2090, -3230, 7315)), 1, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0232 : BasePool := (.leaf ⟨((855, -4560, 6840), (-2736,
    6327, 4560), (-7752, -2736, -855)), 0, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0233 : BasePool := (.node gPool6p18_pool18_part_0231
    gPool6p18_pool18_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0234 : BasePool := (.node gPool6p18_pool18_part_0230
    gPool6p18_pool18_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0235 : BasePool := (.node gPool6p18_pool18_part_0227
    gPool6p18_pool18_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0236 : BasePool := (.leaf ⟨((3135, -6840, 3420), (6840,
    4161, 2052), (-3420, 2052, 7239)),
    0, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0237 : BasePool := (.leaf ⟨((-7885, -190, 2470), (2470,
    -1235, 7790), (190, 8170, 1235)), 2, 0, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0238 : BasePool := (.node gPool6p18_pool18_part_0236
    gPool6p18_pool18_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0239 : BasePool := (.leaf ⟨((7315, 3230, 2090), (-3610,
    7315, 1330), (-1330, -2090, 7885)), 4, 0, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0240 : BasePool := (.leaf ⟨((-4959, -6612, 0), (4788,
    -3591,
    -5700), (4560, -3420, 5985)), 0, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0241 : BasePool := (.node gPool6p18_pool18_part_0239
    gPool6p18_pool18_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0242 : BasePool := (.node gPool6p18_pool18_part_0238
    gPool6p18_pool18_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0243 : BasePool := (.leaf ⟨((5985, -5700, 0), (3420,
    3591,
    -6612), (4560, 4788, 4959)), 0, 5, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0244 : BasePool := (.leaf ⟨((-6327, -2736, -4560),
    (-4560,
    -855, 6840), (-2736, 7752, -855)), 0, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0245 : BasePool := (.node gPool6p18_pool18_part_0243
    gPool6p18_pool18_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0246 : BasePool := (.leaf ⟨((-7239, 3420, -2052), (3420,
    3135, -6840), (-2052, -6840, -4161)), 0, 2, 0,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0247 : BasePool := (.leaf ⟨((3325, -3610, 6650), (5890,
    -3325, -4750), (4750, 6650, 1235)), 4, 0, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0248 : BasePool := (.node gPool6p18_pool18_part_0246
    gPool6p18_pool18_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0249 : BasePool := (.node gPool6p18_pool18_part_0245
    gPool6p18_pool18_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0250 : BasePool := (.node gPool6p18_pool18_part_0242
    gPool6p18_pool18_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0251 : BasePool := (.node gPool6p18_pool18_part_0235
    gPool6p18_pool18_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0252 : BasePool := (.node gPool6p18_pool18_part_0220
    gPool6p18_pool18_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0253 : BasePool := (.node gPool6p18_pool18_part_0189
    gPool6p18_pool18_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0254 : BasePool := (.node gPool6p18_pool18_part_0126
    gPool6p18_pool18_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0255 : BasePool := (.leaf ⟨((3591, -5700, 4788),
    (3420, 5985, 4560), (-6612, 0, 4959)), 0, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0256 : BasePool := (.leaf ⟨((-6003, 3654, -4350), (2610,
    7395, 2610), (5046, 522, -6525)), 0, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0257 : BasePool := (.node gPool6p18_pool18_part_0255
    gPool6p18_pool18_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0258 : BasePool := (.leaf ⟨((2755, 7790, -190), (5510,
    -1805, 5890), (5510, -2090, -5795)), 4, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0259 : BasePool := (.leaf ⟨((7875, -2250, 1110), (1890,
    7725,
    2250), (-1650, -1890, 7875)), 0, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0260 : BasePool := (.node gPool6p18_pool18_part_0258
    gPool6p18_pool18_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0261 : BasePool := (.node gPool6p18_pool18_part_0257
    gPool6p18_pool18_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0262 : BasePool := (.leaf ⟨((435, -7830, -2610),
    (6786, 1827, -4350), (4698, -1914, 6525)), 0, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0263 : BasePool := (.leaf ⟨((-377, 7540, 3364), (-580,
    3335, -7540), (-8236, -580, 377)), 1, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0264 : BasePool := (.node gPool6p18_pool18_part_0262
    gPool6p18_pool18_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0265 : BasePool := (.leaf ⟨((-6525, 4950, -1110), (2610,
    1725, -7650), (-4350, -6390, -2925)), 0, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0266 : BasePool := (.leaf ⟨((5715, -2610, -5370), (90,
    -7395,
    3690), (-5970, -2610, -5085)), 0, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0267 : BasePool := (.node gPool6p18_pool18_part_0265
    gPool6p18_pool18_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0268 : BasePool := (.node gPool6p18_pool18_part_0264
    gPool6p18_pool18_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0269 : BasePool := (.node gPool6p18_pool18_part_0261
    gPool6p18_pool18_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0270 : BasePool := (.leaf ⟨((-4959, 0,
    -6612), (4560, -5985, -3420), (-4788, -5700, 3591)), 0, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0271 : BasePool := (.leaf ⟨((7105, -1160,
    -4060), (3944, -1015, 7192), (-1508, -8120, -319)), 2, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0272 : BasePool := (.node gPool6p18_pool18_part_0270
    gPool6p18_pool18_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0273 : BasePool := (.leaf ⟨((-7105,
    -1508, -3944), (-4060, 319, 7192), (-1160, 8120, -1015)), 4, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0274 : BasePool := (.leaf ⟨((-5249, -232,
    -6380), (5800, -3625, -4640), (-2668, -7424, 2465)), 3, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0275 : BasePool := (.node gPool6p18_pool18_part_0273
    gPool6p18_pool18_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0276 : BasePool := (.node gPool6p18_pool18_part_0272
    gPool6p18_pool18_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0277 : BasePool := (.leaf ⟨((-7315, -3610, -1330),
    (-3610,
    5453, 5054), (-1330, 5054, -6403)), 1, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0278 : BasePool := (.leaf ⟨((5985, 3420, -4560), (-1596,
    7353, 3420), (5472, -1596, 5985)), 0, 4, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0279 : BasePool := (.node gPool6p18_pool18_part_0277
    gPool6p18_pool18_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0280 : BasePool := (.leaf ⟨((-4553, -2320, 6496), (2320,
    6815, 4060), (-6496, 4060, -3103)), 3, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0281 : BasePool := (.leaf ⟨((1015, 8120, 1160), (5800,
    -1537, 5684), (5800, 116, -5887)), 4, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0282 : BasePool := (.node gPool6p18_pool18_part_0280
    gPool6p18_pool18_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0283 : BasePool := (.node gPool6p18_pool18_part_0279
    gPool6p18_pool18_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0284 : BasePool := (.node gPool6p18_pool18_part_0276
    gPool6p18_pool18_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0285 : BasePool := (.node gPool6p18_pool18_part_0269
    gPool6p18_pool18_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0286 : BasePool := (.leaf ⟨((7395, 2610, -2610), (-3690,
    5085, -5370), (-90, 5970, 5715)),
    0, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0287 : BasePool := (.leaf ⟨((-3325, 6878, -3154), (4750,
    4579, 4978), (5890, 190, -5795)), 1, 6,
    0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0288 : BasePool := (.node gPool6p18_pool18_part_0286
    gPool6p18_pool18_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0289 : BasePool := (.leaf ⟨((5795, 4598, -3686), (5510,
    -6061, 1102), (-2090, -3230, -7315)), 2,
    5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0290 : BasePool := (.leaf ⟨((3591, 6612, 3420), (-4788,
    4959, -4560), (-5700, 0, 5985)), 0, 4, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0291 : BasePool := (.node gPool6p18_pool18_part_0289
    gPool6p18_pool18_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0292 : BasePool := (.node gPool6p18_pool18_part_0288
    gPool6p18_pool18_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0293 : BasePool := (.leaf ⟨((5887, 5800, 116), (1160,
    -1015,
    -8120), (-5684, 5800, -1537)),
    2, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0294 : BasePool := (.leaf ⟨((2835, 2670, 7290), (-7530,
    2835, 1890), (-1890, -7290, 3405)), 0, 0,
    17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0295 : BasePool := (.node gPool6p18_pool18_part_0293
    gPool6p18_pool18_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0296 : BasePool := (.leaf ⟨((-5235, -270, 6390), (1530,
    7965, 1590), (-6210, 2190, -4995)), 0, 0,
    18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0297 : BasePool := (.leaf ⟨((-7315, -1330, -3610),
    (-1330,
    -6403, 5054), (-3610, 5054, 5453)), 1, 6, 0,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0298 : BasePool := (.node gPool6p18_pool18_part_0296
    gPool6p18_pool18_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0299 : BasePool := (.node gPool6p18_pool18_part_0295
    gPool6p18_pool18_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0300 : BasePool := (.node gPool6p18_pool18_part_0292
    gPool6p18_pool18_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0301 : BasePool := (.leaf ⟨((-4579, 4978, -4750), (-190,
    -5795, -5890), (-6878,
    -3154, 3325)), 3, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0302 : BasePool := (.leaf ⟨((-3325, -6878, -3154),
    (-4750,
    4579, -4978), (5890,
    -190, -5795)), 3, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0303 : BasePool := (.node gPool6p18_pool18_part_0301
    gPool6p18_pool18_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0304 : BasePool := (.leaf ⟨((-4617, 456, 6840), (6840,
    855,
    4560), (-456,
    8208, -855)), 0, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0305 : BasePool := (.leaf ⟨((-1485, -6450, 4950), (-7050,
    -1485, -4050), (4050,
    -4950, -5235)), 0, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0306 : BasePool := (.node gPool6p18_pool18_part_0304
    gPool6p18_pool18_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0307 : BasePool := (.node gPool6p18_pool18_part_0303
    gPool6p18_pool18_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0308 : BasePool := (.leaf ⟨((5715, 5370, -2610), (5970,
    -5085,
    2610), (90, -3690, -7395)), 0, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0309 : BasePool := (.leaf ⟨((8205, 90, -990), (-990,
    1485,
    -8070), (90,
    8130, 1485)), 0, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0310 : BasePool := (.node gPool6p18_pool18_part_0308
    gPool6p18_pool18_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0311 : BasePool := (.leaf ⟨((3405, 7290, 1890), (1890,
    -2835, 7530), (7290,
    -2670, -2835)), 0, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0312 : BasePool := (.leaf ⟨((5795, 4826, -3382), (5510,
    -2755, 5510), (2090,
    -6118, -5149)), 1, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0313 : BasePool := (.node gPool6p18_pool18_part_0311
    gPool6p18_pool18_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0314 : BasePool := (.node gPool6p18_pool18_part_0310
    gPool6p18_pool18_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0315 : BasePool := (.node gPool6p18_pool18_part_0307
    gPool6p18_pool18_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0316 : BasePool := (.node gPool6p18_pool18_part_0300
    gPool6p18_pool18_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0317 : BasePool := (.node gPool6p18_pool18_part_0285
    gPool6p18_pool18_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0318 : BasePool := (.leaf ⟨((6973, 3914,
    -2090), (-3686, 7277, 1330), (2470, -190, 7885)), 3, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0319 : BasePool := (.leaf ⟨((7511, -2320, -2552),
    (-3248, -6815, -3364), (-1160, 4060, -7105)), 2, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0320 : BasePool := (.node gPool6p18_pool18_part_0318
    gPool6p18_pool18_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0321 : BasePool := (.leaf ⟨((7395, -2610,
    -2610), (3690, 5085, 5370), (-90, -5970, 5715)), 0, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0322 : BasePool := (.leaf ⟨((7875, -2250, -1110),
    (1890, 7725, -2250), (1650, 1890, 7875)), 0, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0323 : BasePool := (.node gPool6p18_pool18_part_0321
    gPool6p18_pool18_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0324 : BasePool := (.node gPool6p18_pool18_part_0320
    gPool6p18_pool18_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0325 : BasePool := (.leaf ⟨((6045, -5310,
    -1890), (3510, 5715, -4830), (4410, 2730, 6435)), 0, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0326 : BasePool := (.leaf ⟨((-1485, -8130, 90),
    (8070, -1485, -990), (990, -90, 8205)), 0, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0327 : BasePool := (.node gPool6p18_pool18_part_0325
    gPool6p18_pool18_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0328 : BasePool := (.leaf ⟨((-5149, 5510, -3382),
    (-6118, -2755, 4826), (2090, 5510, 5795)), 1, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0329 : BasePool := (.leaf ⟨((-4579, -190, 6878), (-4978,
    5795, -3154), (-4750, -5890, -3325)), 1, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0330 : BasePool := (.node gPool6p18_pool18_part_0328
    gPool6p18_pool18_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0331 : BasePool := (.node gPool6p18_pool18_part_0327
    gPool6p18_pool18_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0332 : BasePool := (.node gPool6p18_pool18_part_0324
    gPool6p18_pool18_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0333 : BasePool := (.leaf ⟨((-6045,
    3510, 4410), (-5310, -5715, -2730), (1890, -4830, 6435)), 0, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0334 : BasePool := (.leaf ⟨((-4365,
    -6990, 630), (-1110, -45, -8190), (6930, -4410, -915)), 0, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0335 : BasePool := (.node gPool6p18_pool18_part_0333
    gPool6p18_pool18_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0336 : BasePool := (.leaf ⟨((-5795, 5890, 190), (-3154,
    -3325, 6878), (4978, 4750, 4579)), 1, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0337 : BasePool := (.leaf ⟨((-7315, 2090, 3230), (2090,
    -3667, 7106), (3230, 7106, 2717)), 1, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0338 : BasePool := (.node gPool6p18_pool18_part_0336
    gPool6p18_pool18_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0339 : BasePool := (.node gPool6p18_pool18_part_0335
    gPool6p18_pool18_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0340 : BasePool := (.leaf ⟨((6061, -3230, 4598), (1102,
    7315, 3686), (-5510, -2090, 5795)), 2, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0341 : BasePool := (.leaf ⟨((-7885, -2470, 190), (2090,
    -6973, -3914), (1330, -3686, 7277)), 2, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0342 : BasePool := (.node gPool6p18_pool18_part_0340
    gPool6p18_pool18_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0343 : BasePool := (.leaf ⟨((-4883, 6194, -2470), (494,
    -2717, -7790), (-6650, -4750, 1235)), 4, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0344 : BasePool := (.leaf ⟨((-7315, -266, 3838), (3610,
    -3325, 6650), (1330, 7562, 3059)), 4, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0345 : BasePool := (.node gPool6p18_pool18_part_0343
    gPool6p18_pool18_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0346 : BasePool := (.node gPool6p18_pool18_part_0342
    gPool6p18_pool18_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0347 : BasePool := (.node gPool6p18_pool18_part_0339
    gPool6p18_pool18_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0348 : BasePool := (.node gPool6p18_pool18_part_0332
    gPool6p18_pool18_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0349 : BasePool := (.leaf ⟨((-5715, 5970, 90), (-5370,
    -5085, -3690), (-2610, -2610, 7395)),
    0, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0350 : BasePool := (.leaf ⟨((-5491, 1862, -5890), (2470,
    7885, 190), (5662, -1634, -5795)), 1, 1,
    0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0351 : BasePool := (.node gPool6p18_pool18_part_0349
    gPool6p18_pool18_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0352 : BasePool := (.leaf ⟨((-3335, -580, 7540), (7340,
    1735, 3380), (-1820, 8060, -185)), 3, 0,
    2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0353 : BasePool := (.leaf ⟨((-5715, 90, -5970), (-2610,
    7395, 2610), (5370, 3690, -5085)), 0, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0354 : BasePool := (.node gPool6p18_pool18_part_0352
    gPool6p18_pool18_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0355 : BasePool := (.node gPool6p18_pool18_part_0351
    gPool6p18_pool18_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0356 : BasePool := (.leaf ⟨((7395, 2610, 2610), (-90,
    -5715,
    5970), (3690, -5370, -5085)), 0, 0,
    12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0357 : BasePool := (.leaf ⟨((6435, -1890, 4830), (4410,
    6045, -3510), (-2730, 5310, 5715)), 0, 0, 19,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0358 : BasePool := (.node gPool6p18_pool18_part_0356
    gPool6p18_pool18_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0359 : BasePool := (.leaf ⟨((4365, 630, -6990), (6930,
    915,
    4410), (1110, -8190, -45)), 0, 0, 20,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0360 : BasePool := (.leaf ⟨((3325, 266, -7562), (3610,
    -7315, 1330), (-6650, -3838, -3059)), 3, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0361 : BasePool := (.node gPool6p18_pool18_part_0359
    gPool6p18_pool18_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0362 : BasePool := (.node gPool6p18_pool18_part_0358
    gPool6p18_pool18_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0363 : BasePool := (.node gPool6p18_pool18_part_0355
    gPool6p18_pool18_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0364 : BasePool := (.leaf ⟨((-3325, 4750, 5890), (-1102,
    6061, -5510), (-7486, -3002,
    -1805)), 4, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0365 : BasePool := (.leaf ⟨((-3905, -1340, 7160), (5060,
    5345, 3760), (-5240, 6160,
    -1705)), 2, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0366 : BasePool := (.node gPool6p18_pool18_part_0364
    gPool6p18_pool18_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0367 : BasePool := (.leaf ⟨((-7615, -680, 3140), (2360,
    -6665, 4280), (2180, 4840,
    6335)), 3, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0368 : BasePool := (.leaf ⟨((-4865, -1780, 6440), (4340,
    5215, 4720), (-5080, 6160,
    -2135)), 4, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0369 : BasePool := (.node gPool6p18_pool18_part_0367
    gPool6p18_pool18_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0370 : BasePool := (.node gPool6p18_pool18_part_0366
    gPool6p18_pool18_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0371 : BasePool := (.leaf ⟨((7395, 2610, 2610), (2286,
    -7827, 1350), (2898,
    -486, -7725)), 0, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0372 : BasePool := (.leaf ⟨((6435, 2730, -4410), (-4830,
    5715, -3510), (1890, 5310,
    6045)), 0, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0373 : BasePool := (.node gPool6p18_pool18_part_0371
    gPool6p18_pool18_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0374 : BasePool := (.leaf ⟨((-5085, -6510, -270), (3210,
    -2205, -7290), (5670,
    -4590, 3885)), 0, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0375 : BasePool := (.leaf ⟨((-435, -3870, -7290), (7830,
    2115, -1590), (2610, -6990,
    3555)), 0, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0376 : BasePool := (.node gPool6p18_pool18_part_0374
    gPool6p18_pool18_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0377 : BasePool := (.node gPool6p18_pool18_part_0373
    gPool6p18_pool18_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0378 : BasePool := (.node gPool6p18_pool18_part_0370
    gPool6p18_pool18_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0379 : BasePool := (.node gPool6p18_pool18_part_0363
    gPool6p18_pool18_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0380 : BasePool := (.node gPool6p18_pool18_part_0348
    gPool6p18_pool18_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0381 : BasePool := (.node gPool6p18_pool18_part_0317
    gPool6p18_pool18_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0382 : BasePool := (.leaf ⟨((2835, 4890,
    -6030), (-6510, 4995, 990), (4230, 4410, 5565)), 0, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0383 : BasePool := (.leaf ⟨((-5715, -2730, -5310),
    (-4830, 6435, 1890), (3510, 4410, -6045)), 0, 0, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0384 : BasePool := (.node gPool6p18_pool18_part_0382
    gPool6p18_pool18_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0385 : BasePool := (.leaf ⟨((5085, 3210,
    -5670), (6510, -2205, 4590), (270, -7290, -3885)), 0, 0, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0386 : BasePool := (.leaf ⟨((-7885, 874,
    -2318), (-2090, 1805, 7790), (1330, 8018, -1501)), 4, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0387 : BasePool := (.node gPool6p18_pool18_part_0385
    gPool6p18_pool18_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0388 : BasePool := (.node gPool6p18_pool18_part_0384
    gPool6p18_pool18_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0389 : BasePool := (.leaf ⟨((4865, 5960, 3020), (-4120,
    -265, 7160), (5260, -5720, 2815)), 1, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0390 : BasePool := (.leaf ⟨((-3745, 7340, -640), (340,
    -545,
    -8240), (-7360, -3760, -55)), 1, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0391 : BasePool := (.node gPool6p18_pool18_part_0389
    gPool6p18_pool18_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0392 : BasePool := (.leaf ⟨((3625, -7400, 640), (-5800,
    -3265, -4900), (4640, 1700, -6625)), 1, 0, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0393 : BasePool := (.leaf ⟨((6335, 1160, -5180), (-5080,
    -1015, -6440), (-1540, 8120, -65)), 2, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0394 : BasePool := (.node gPool6p18_pool18_part_0392
    gPool6p18_pool18_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0395 : BasePool := (.node gPool6p18_pool18_part_0391
    gPool6p18_pool18_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0396 : BasePool := (.node gPool6p18_pool18_part_0388
    gPool6p18_pool18_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0397 : BasePool := (.leaf ⟨((-7865, -2020, 1540), (-2540,
    6215, -4820), (20, -5060, -6535)), 3, 0,
    3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0398 : BasePool := (.leaf ⟨((4255, 5060, 4960), (-4540,
    -2495, 6440), (5440, -6040, 1495)), 3, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0399 : BasePool := (.node gPool6p18_pool18_part_0397
    gPool6p18_pool18_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0400 : BasePool := (.leaf ⟨((8095, -1660, 160), (1540,
    7745,
    2440), (-640, -2360, 7895)), 3, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0401 : BasePool := (.leaf ⟨((1505, 7840, 2140), (7040,
    -2345, 3640), (4060, 1160, -7105)), 4, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0402 : BasePool := (.node gPool6p18_pool18_part_0400
    gPool6p18_pool18_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0403 : BasePool := (.node gPool6p18_pool18_part_0399
    gPool6p18_pool18_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0404 : BasePool := (.leaf ⟨((-6579, 3378, 3690), (4878,
    2979, 5970), (1110, 6930, -4365)), 0, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0405 : BasePool := (.leaf ⟨((7155, 2190, -3510), (-4014,
    5373, -4830), (1002, 5886, 5715)), 0, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0406 : BasePool := (.node gPool6p18_pool18_part_0404
    gPool6p18_pool18_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0407 : BasePool := (.leaf ⟨((-5139, -2502, 5970), (-3702,
    7389, -90), (-5310, -2730, -5715)), 0, 1, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0408 : BasePool := (.leaf ⟨((5235, -2502, -5886), (6390,
    1725, 4950), (-270, -7686, 3027)), 0, 5, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0409 : BasePool := (.node gPool6p18_pool18_part_0407
    gPool6p18_pool18_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0410 : BasePool := (.node gPool6p18_pool18_part_0406
    gPool6p18_pool18_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0411 : BasePool := (.node gPool6p18_pool18_part_0403
    gPool6p18_pool18_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0412 : BasePool := (.node gPool6p18_pool18_part_0396
    gPool6p18_pool18_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0413 : BasePool := (.leaf ⟨((7725, -1278, -2646), (2610,
    -435, 7830),
    (-1350, -8154, -3)), 0, 6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0414 : BasePool := (.leaf ⟨((-7155, -4014, 1002), (-2190,
    5373, 5886), (-3510,
    4830, -5715)), 0, 6, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0415 : BasePool := (.node gPool6p18_pool18_part_0413
    gPool6p18_pool18_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0416 : BasePool := (.leaf ⟨((2115, 7914, 1098), (7830,
    -1827, -1914),
    (-1590, 1530, -7965)), 0, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0417 : BasePool := (.leaf ⟨((7155, 354, -4122), (-2610,
    -6003, -5046),
    (-3210, 5670, -5085)), 0, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0418 : BasePool := (.node gPool6p18_pool18_part_0416
    gPool6p18_pool18_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0419 : BasePool := (.node gPool6p18_pool18_part_0415
    gPool6p18_pool18_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0420 : BasePool := (.leaf ⟨((-4995, -2562, 6066), (6210,
    -4365, 3270), (2190, 6534, 4563)), 0, 6, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0421 : BasePool := (.leaf ⟨((-2835, -7530, 1890), (-4230,
    -189,
    -7098), (6510, -3402, -3789)), 0, 6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0422 : BasePool := (.node gPool6p18_pool18_part_0420
    gPool6p18_pool18_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0423 : BasePool := (.leaf ⟨((5085, 5370, 3690), (-5970,
    5715, -90), (-2610, -2610, 7395)), 0, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0424 : BasePool := (.leaf ⟨((4995, 6510, 990), (-4890,
    2835,
    6030), (4410, -4230, 5565)), 0, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0425 : BasePool := (.node gPool6p18_pool18_part_0423
    gPool6p18_pool18_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0426 : BasePool := (.node gPool6p18_pool18_part_0422
    gPool6p18_pool18_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0427 : BasePool := (.node gPool6p18_pool18_part_0419
    gPool6p18_pool18_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0428 : BasePool := (.leaf ⟨((-2925, 4350,
    -6390), (1110, -6525, -4950), (-7650, -2610, 1725)), 0, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0429 : BasePool := (.leaf ⟨((4865, 1160,
    -6580), (-6680, 1015, -4760), (140, 8120, 1535)), 1, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0430 : BasePool := (.node gPool6p18_pool18_part_0428
    gPool6p18_pool18_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0431 : BasePool := (.leaf ⟨((2615, 6320,
    4640), (7760, -2785, -580), (1120, 4540, -6815)), 1, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0432 : BasePool := (.leaf ⟨((-6905, -1340, -4340),
    (4460, -505, -6940), (860, -8140, 1145)), 1, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0433 : BasePool := (.node gPool6p18_pool18_part_0431
    gPool6p18_pool18_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0434 : BasePool := (.node gPool6p18_pool18_part_0430
    gPool6p18_pool18_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0435 : BasePool := (.leaf ⟨((6535, 1540,
    -4820), (20, 7865, 2540), (5060, -2020, 6215)), 1, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0436 : BasePool := (.leaf ⟨((6215, -1420, -5260),
    (860, 8135, -1180), (5380, 340, 6265)), 1, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0437 : BasePool := (.node gPool6p18_pool18_part_0435
    gPool6p18_pool18_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0438 : BasePool := (.leaf ⟨((-5345, 6160, -1340),
    (-3760, -1705, 7160), (5060, 5240, 3905)), 1, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0439 : BasePool := (.leaf ⟨((-4105, 7160, -440), (6440,
    3455, -3860), (-3160, -2260, -7295)), 2, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0440 : BasePool := (.node gPool6p18_pool18_part_0438
    gPool6p18_pool18_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0441 : BasePool := (.node gPool6p18_pool18_part_0437
    gPool6p18_pool18_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0442 : BasePool := (.node gPool6p18_pool18_part_0434
    gPool6p18_pool18_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0443 : BasePool := (.node gPool6p18_pool18_part_0427
    gPool6p18_pool18_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0444 : BasePool := (.node gPool6p18_pool18_part_0412
    gPool6p18_pool18_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0445 : BasePool := (.leaf ⟨((-8135, 1420, -340), (860,
    6215,
    5380), (1180, 5260, -6265)), 2, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0446 : BasePool := (.leaf ⟨((6215, -1420, 5260), (860,
    8135,
    1180), (-5380, -340, 6265)), 2, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0447 : BasePool := (.node gPool6p18_pool18_part_0445
    gPool6p18_pool18_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0448 : BasePool := (.leaf ⟨((-5695, 5860, -1240), (5660,
    4705, -3760), (-1960, -3440, -7255)), 3, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0449 : BasePool := (.leaf ⟨((4025, 6100, 3860), (-6500,
    4985, -1100), (-3140, -2500, 7225)), 3, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0450 : BasePool := (.node gPool6p18_pool18_part_0448
    gPool6p18_pool18_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0451 : BasePool := (.node gPool6p18_pool18_part_0447
    gPool6p18_pool18_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0452 : BasePool := (.leaf ⟨((-5975, 4400, 3640), (-5200,
    -2015, -6100), (-2360, -6700, 4225)), 3, 0, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0453 : BasePool := (.leaf ⟨((-1985, -7900, -1400), (3100,
    575, -7640), (7400, -2360, 2825)), 3, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0454 : BasePool := (.node gPool6p18_pool18_part_0452
    gPool6p18_pool18_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0455 : BasePool := (.leaf ⟨((7415, 3640, 280), (-280,
    -65,
    8260), (3640, -7420, 65)), 4, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0456 : BasePool := (.leaf ⟨((2615, 6880, 3760), (7840,
    -2335, -1180), (80, 3940, -7265)), 4, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0457 : BasePool := (.node gPool6p18_pool18_part_0455
    gPool6p18_pool18_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0458 : BasePool := (.node gPool6p18_pool18_part_0454
    gPool6p18_pool18_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0459 : BasePool := (.node gPool6p18_pool18_part_0451
    gPool6p18_pool18_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0460 : BasePool := (.leaf ⟨((5215, -6160, -1780), (-4720,
    -2135, -6440), (4340, 5080, -4865)), 4,
    0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0461 : BasePool := (.leaf ⟨((4995, -990, 6510), (-1266,
    -8163, -270), (6462, -834, -5085)), 0, 1, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0462 : BasePool := (.node gPool6p18_pool18_part_0460
    gPool6p18_pool18_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0463 : BasePool := (.leaf ⟨((-2205, -7290, 3210), (-2454,
    -2547, -7470), (7578, -2946, -1485)), 0,
    1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0464 : BasePool := (.leaf ⟨((3699, -1218, -7290), (7218,
    2349, 3270), (1590, -7830, 2115)), 0, 1, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0465 : BasePool := (.node gPool6p18_pool18_part_0463
    gPool6p18_pool18_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0466 : BasePool := (.node gPool6p18_pool18_part_0462
    gPool6p18_pool18_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0467 : BasePool := (.leaf ⟨((-7155, 2610, -3210), (354,
    -6003, -5670), (-4122, -5046, 5085)),
    0, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0468 : BasePool := (.leaf ⟨((1725, -4950, 6390), (-4554,
    4803, 4950), (-6678, -4554, -1725)), 0, 1,
    17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0469 : BasePool := (.node gPool6p18_pool18_part_0467
    gPool6p18_pool18_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0470 : BasePool := (.leaf ⟨((6003, 1854, 5370), (4350,
    -6525, -2610), (3654, 4722, -5715)), 0,
    1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0471 : BasePool := (.leaf ⟨((-5085, 2610, 5970), (-2082,
    6525, -4626), (-6174, -4350, -3357)), 0, 2,
    2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0472 : BasePool := (.node gPool6p18_pool18_part_0470
    gPool6p18_pool18_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0473 : BasePool := (.node gPool6p18_pool18_part_0469
    gPool6p18_pool18_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0474 : BasePool := (.node gPool6p18_pool18_part_0466
    gPool6p18_pool18_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0475 : BasePool := (.node gPool6p18_pool18_part_0459
    gPool6p18_pool18_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0476 : BasePool := (.leaf ⟨((-5613, -90, 6066), (-666,
    -8205, -738),
    (6030, -990, 5565)), 0, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0477 : BasePool := (.leaf ⟨((-4131, 7050, 1242), (90,
    1485,
    -8130), (-7158,
    -4050, -819)), 0, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0478 : BasePool := (.node gPool6p18_pool18_part_0476
    gPool6p18_pool18_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0479 : BasePool := (.leaf ⟨((7533, 3006, 1590), (2670,
    -2835, -7290),
    (-2106, 7158, -3555)), 0, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0480 : BasePool := (.leaf ⟨((-4365, 4698, 5214), (1110,
    6525, -4950),
    (-6930, -1914, -4077)), 0, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0481 : BasePool := (.node gPool6p18_pool18_part_0479
    gPool6p18_pool18_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0482 : BasePool := (.node gPool6p18_pool18_part_0478
    gPool6p18_pool18_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0483 : BasePool := (.leaf ⟨((5235, 4950, -4050), (-1530,
    6051, 5418), (6210, -2682, 4749)), 0, 5, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0484 : BasePool := (.leaf ⟨((-6525, 5046, -522), (-4950,
    -6147,
    2454), (1110, 2250, 7875)), 0, 5, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0485 : BasePool := (.node gPool6p18_pool18_part_0483
    gPool6p18_pool18_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0486 : BasePool := (.leaf ⟨((4365, -5970, 3690), (6930,
    2979,
    -3378), (1110, 4878, 6579)), 0, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0487 : BasePool := (.leaf ⟨((6525, -4698, -1914), (-4890,
    -4995,
    -4410), (1350, 4614, -6723)), 0, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0488 : BasePool := (.node gPool6p18_pool18_part_0486
    gPool6p18_pool18_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0489 : BasePool := (.node gPool6p18_pool18_part_0485
    gPool6p18_pool18_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0490 : BasePool := (.node gPool6p18_pool18_part_0482
    gPool6p18_pool18_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0491 : BasePool := (.leaf ⟨((-5235, 5274,
    -3618), (-1530, 3507, 7326), (6210, 5310, -1245)), 0, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0492 : BasePool := (.leaf ⟨((6435, -4998, 1386),
    (4410, 6435, 2730), (-2730, -1386, 7677)), 0, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0493 : BasePool := (.node gPool6p18_pool18_part_0491
    gPool6p18_pool18_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0494 : BasePool := (.leaf ⟨((-7395, 522,
    -3654), (-3690, -1245, 7290), (-90, 8154, 1347)), 0, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0495 : BasePool := (.leaf ⟨((2925, -7722, 354),
    (1110, 45, -8190), (7650, 2946, 1053)), 0, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0496 : BasePool := (.node gPool6p18_pool18_part_0494
    gPool6p18_pool18_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0497 : BasePool := (.node gPool6p18_pool18_part_0493
    gPool6p18_pool18_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0498 : BasePool := (.leaf ⟨((6525, 3294,
    -3858), (4350, -6867, 1494), (-2610, -3210, -7155)), 0, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0499 : BasePool := (.leaf ⟨((6045, 5454,
    -1422), (-1890, -3, -8046), (-5310, 6210, 1245)), 0, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0500 : BasePool := (.node gPool6p18_pool18_part_0498
    gPool6p18_pool18_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0501 : BasePool := (.leaf ⟨((-5085, -834,
    6462), (-270, -8163, -1266), (6510, -990, 4995)), 0, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0502 : BasePool := (.leaf ⟨((-4365, 3690, -5970),
    (1110, -6579, -4878), (-6930, -3378, 2979)), 0, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0503 : BasePool := (.node gPool6p18_pool18_part_0501
    gPool6p18_pool18_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0504 : BasePool := (.node gPool6p18_pool18_part_0500
    gPool6p18_pool18_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0505 : BasePool := (.node gPool6p18_pool18_part_0497
    gPool6p18_pool18_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0506 : BasePool := (.node gPool6p18_pool18_part_0490
    gPool6p18_pool18_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0507 : BasePool := (.node gPool6p18_pool18_part_0475
    gPool6p18_pool18_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0508 : BasePool := (.node gPool6p18_pool18_part_0444
    gPool6p18_pool18_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0509 : BasePool := (.node gPool6p18_pool18_part_0381
    gPool6p18_pool18_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p18_pool18_part_0510 : BasePool := (.node gPool6p18_pool18_part_0254
    gPool6p18_pool18_part_0509)

/-- Generated certificate root. -/
noncomputable def pool18 : BasePool := gPool6p18_pool18_part_0510

theorem pool18_ok : poolValid 19 29 dirs19 dirs29 pool18 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
