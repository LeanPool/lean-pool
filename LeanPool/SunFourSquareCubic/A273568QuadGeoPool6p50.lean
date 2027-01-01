/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p50 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool50` for the quad geo pool6p50 case. -/
noncomputable abbrev gPool6p50_pool50_part_0000 : BasePool := (.leaf ⟨((-4423, -164, 6980), (5764,
    4577, 3760), (-3940, 6880, -2335)), 3, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0001 : BasePool := (.leaf ⟨((-3137, 2684, -7160), (-316,
    7687,
    3020), (7640, 1420, -2815)), 3, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0002 : BasePool := (.node gPool6p50_pool50_part_0000
    gPool6p50_pool50_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0003 : BasePool := (.leaf ⟨((-6913, 3016, 3380), (3016,
    -1537, 7540), (3380, 7540, 185)), 3, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0004 : BasePool := (.leaf ⟨((7337, 3016, -2320), (-3784,
    6313,
    -3760), (400, 4400, 6985)), 3, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0005 : BasePool := (.node gPool6p50_pool50_part_0003
    gPool6p50_pool50_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0006 : BasePool := (.node gPool6p50_pool50_part_0002
    gPool6p50_pool50_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0007 : BasePool := (.leaf ⟨((-3961, -1700, 7052),
    (3452, 6625, 3536), (-6380, 4640, -2465)), 3, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0008 : BasePool := (.leaf ⟨((-5921, -3760, 4372), (4672,
    545, 6796), (-3380, 7340, 1735)), 3, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0009 : BasePool := (.node gPool6p50_pool50_part_0007
    gPool6p50_pool50_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0010 : BasePool := (.leaf ⟨((5953, -580, 5704), (5060,
    -3335, -5620), (2696, 7540, -2047)), 3, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0011 : BasePool := (.leaf ⟨((-2783, -640, 7756), (6160,
    -5215,
    1780), (4756, 6380, 2233)), 3, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0012 : BasePool := (.node gPool6p50_pool50_part_0010
    gPool6p50_pool50_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0013 : BasePool := (.node gPool6p50_pool50_part_0009
    gPool6p50_pool50_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0014 : BasePool := (.node gPool6p50_pool50_part_0006
    gPool6p50_pool50_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0015 : BasePool := (.leaf ⟨((1663, 6380,
    4984), (-7340, 3335, -1820), (-3416, -4060, 6337)), 3, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0016 : BasePool := (.leaf ⟨((5129, -6440, 728),
    (728, 1495, 8096), (-6440, -4960, 1495)), 3, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0017 : BasePool := (.node gPool6p50_pool50_part_0015
    gPool6p50_pool50_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0018 : BasePool := (.leaf ⟨((55, -640, -8240),
    (-7424, -3625, 232), (-3632, 7400, -599)), 3, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0019 : BasePool := (.leaf ⟨((3199, 1160, -7532), (4168,
    -7105, 676), (-6380, -4060, -3335)), 3, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0020 : BasePool := (.node gPool6p50_pool50_part_0018
    gPool6p50_pool50_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0021 : BasePool := (.node gPool6p50_pool50_part_0017
    gPool6p50_pool50_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0022 : BasePool := (.leaf ⟨((-4001, 20,
    -7232), (1268, -8135, -724), (-7120, -1460, 3935)), 3, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0023 : BasePool := (.leaf ⟨((-2135, -2320,
    -7640), (3152, -7511, 1400), (-7336, -2552, 2825)), 3, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0024 : BasePool := (.node gPool6p50_pool50_part_0022
    gPool6p50_pool50_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0025 : BasePool := (.leaf ⟨((-505, 6940,
    4460), (3812, 4159, -6040), (-7316, 1688, -3455)), 3, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0026 : BasePool := (.leaf ⟨((-1985, 5480,
    5860), (5048, -3839, 5300), (6236, 4852, -2425)), 3, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0027 : BasePool := (.node gPool6p50_pool50_part_0025
    gPool6p50_pool50_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0028 : BasePool := (.node gPool6p50_pool50_part_0024
    gPool6p50_pool50_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0029 : BasePool := (.node gPool6p50_pool50_part_0021
    gPool6p50_pool50_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0030 : BasePool := (.node gPool6p50_pool50_part_0014
    gPool6p50_pool50_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0031 : BasePool := (.leaf ⟨((-991, -7412, -3520), (2260,
    -3655, 7060), (-7888, -116, 2465)), 3, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0032 : BasePool := (.leaf ⟨((-5503, 904, -6100), (-3896,
    -6847, 2500), (-4780, 4540, 4985)), 3, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0033 : BasePool := (.node gPool6p50_pool50_part_0031
    gPool6p50_pool50_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0034 : BasePool := (.leaf ⟨((-1799, 332, -8060), (-5740,
    -5855, 1040), (-5668, 5824, 1505)), 3, 4, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0035 : BasePool := (.leaf ⟨((5335, -1144, 6208), (5240,
    5335, -3520), (-3520, 6208, 4169)), 3, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0036 : BasePool := (.node gPool6p50_pool50_part_0034
    gPool6p50_pool50_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0037 : BasePool := (.node gPool6p50_pool50_part_0033
    gPool6p50_pool50_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0038 : BasePool := (.leaf ⟨((-2135, 368, -7976), (-4720,
    6601, 1568), (6440, 4960, -1495)), 3, 5,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0039 : BasePool := (.leaf ⟨((7255, 2264, -3248), (-1960,
    7945, 1160), (3440, -248, 7511)), 3, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0040 : BasePool := (.node gPool6p50_pool50_part_0038
    gPool6p50_pool50_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0041 : BasePool := (.leaf ⟨((6535, 2828, -4196), (-3020,
    7679, 472), (4060, 1160, 7105)), 3, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0042 : BasePool := (.leaf ⟨((4255, 368, -7076), (4960,
    -6049, 2668), (-5060, -5620, -3335)), 3, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0043 : BasePool := (.node gPool6p50_pool50_part_0041
    gPool6p50_pool50_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0044 : BasePool := (.node gPool6p50_pool50_part_0040
    gPool6p50_pool50_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0045 : BasePool := (.node gPool6p50_pool50_part_0037
    gPool6p50_pool50_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0046 : BasePool := (.leaf ⟨((-1015, 2488, -7816), (8120,
    -809, -1312), (-1160, -7840,
    -2345)), 3, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0047 : BasePool := (.leaf ⟨((3265, 3704, 6628), (-440,
    7295,
    -3860), (-7580, 1172,
    3079)), 3, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0048 : BasePool := (.node gPool6p50_pool50_part_0046
    gPool6p50_pool50_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0049 : BasePool := (.leaf ⟨((-3935, 4820, 5440), (-6220,
    967, -5356), (-3760,
    -6644, 3167)), 3, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0050 : BasePool := (.leaf ⟨((-7585, -1856, 2708), (2960,
    -6815, 3620), (1420, 4292,
    6919)), 3, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0051 : BasePool := (.node gPool6p50_pool50_part_0049
    gPool6p50_pool50_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0052 : BasePool := (.node gPool6p50_pool50_part_0048
    gPool6p50_pool50_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0053 : BasePool := (.leaf ⟨((-1735, 580, 8060), (1700,
    -8033, 944), (7900,
    1856, 1567)), 3, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0054 : BasePool := (.leaf ⟨((575, -4904, -6628), (-7640,
    -2815, 1420), (-3100, 6028,
    -4729)), 3, 6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0055 : BasePool := (.node gPool6p50_pool50_part_0053
    gPool6p50_pool50_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0056 : BasePool := (.leaf ⟨((-577, -1736, -8060), (1736,
    7873, -1820), (8060,
    -1820, -185)), 4, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0057 : BasePool := (.leaf ⟨((-6143, 4376, 3380), (-1576,
    3457, -7340), (-5300,
    -6100, -1735)), 4, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0058 : BasePool := (.node gPool6p50_pool50_part_0056
    gPool6p50_pool50_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0059 : BasePool := (.node gPool6p50_pool50_part_0055
    gPool6p50_pool50_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0060 : BasePool := (.node gPool6p50_pool50_part_0052
    gPool6p50_pool50_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0061 : BasePool := (.node gPool6p50_pool50_part_0045
    gPool6p50_pool50_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0062 : BasePool := (.node gPool6p50_pool50_part_0030
    gPool6p50_pool50_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0063 : BasePool := (.leaf ⟨((-8095, 1540,
    640), (868, 6599, -4900), (-1424, -4732, -6625)), 4, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0064 : BasePool := (.leaf ⟨((-6905, 4460, 860),
    (2668, 5249, -5800), (-3676, -4568, -5825)), 4, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0065 : BasePool := (.node gPool6p50_pool50_part_0063
    gPool6p50_pool50_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0066 : BasePool := (.leaf ⟨((5249, 232,
    -6380), (6040, 2495, 5060), (2068, -7876, 1415)), 4, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0067 : BasePool := (.leaf ⟨((2183, -7556,
    -2540), (-7844, -1567, -2080), (1420, 2960, -7585)), 4, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0068 : BasePool := (.node gPool6p50_pool50_part_0066
    gPool6p50_pool50_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0069 : BasePool := (.node gPool6p50_pool50_part_0065
    gPool6p50_pool50_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0070 : BasePool := (.leaf ⟨((-647, -2596, 7820), (-4796,
    6497, 1760), (-6700, -4400, -2015)), 4, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0071 : BasePool := (.leaf ⟨((-545, -3760, 7340), (-5216,
    5855, 2612), (-6388, -4460, -2759)), 4, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0072 : BasePool := (.node gPool6p50_pool50_part_0070
    gPool6p50_pool50_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0073 : BasePool := (.leaf ⟨((-6625, 640, 4900), (4144,
    -3745, 6092), (2692, 7340, 2681)), 4, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0074 : BasePool := (.leaf ⟨((4871, 1180, -6572), (2428,
    7265, 3104), (6220, -3760, 3935)), 4, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0075 : BasePool := (.node gPool6p50_pool50_part_0073
    gPool6p50_pool50_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0076 : BasePool := (.node gPool6p50_pool50_part_0072
    gPool6p50_pool50_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0077 : BasePool := (.node gPool6p50_pool50_part_0069
    gPool6p50_pool50_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0078 : BasePool := (.leaf ⟨((-673, -3020, -7664), (-6100,
    -4985, 2500), (-5536, 5860, -1823)), 4,
    2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0079 : BasePool := (.leaf ⟨((-3137, 7160, 2684), (-7640,
    -2815, -1420), (-316, -3020, 7687)), 4, 2,
    15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0080 : BasePool := (.node gPool6p50_pool50_part_0078
    gPool6p50_pool50_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0081 : BasePool := (.leaf ⟨((-1, 8140, 1432), (7732,
    -505,
    2876), (2920, 1340, -7615)), 4, 2,
    19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0082 : BasePool := (.leaf ⟨((-6391, 5080, 1288), (88,
    2135,
    -7984), (-5240, -6160, -1705)), 4, 3, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0083 : BasePool := (.node gPool6p50_pool50_part_0081
    gPool6p50_pool50_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0084 : BasePool := (.node gPool6p50_pool50_part_0080
    gPool6p50_pool50_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0085 : BasePool := (.leaf ⟨((-5921, 3440, 4628), (2272,
    -4705, 6404), (5300, 5860, 2425)),
    4, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0086 : BasePool := (.leaf ⟨((-4831, -3380, -5792),
    (-6292,
    -185, 5356), (-2320, 7540, -2465)), 4,
    3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0087 : BasePool := (.node gPool6p50_pool50_part_0085
    gPool6p50_pool50_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0088 : BasePool := (.leaf ⟨((-5663, -220, -6016), (-6020,
    185, 5660), (-16, 8260, -287)), 4,
    3, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0089 : BasePool := (.leaf ⟨((3385, 20, -7540), (6740,
    -3713,
    3016), (-3380, -7384, -1537)), 4, 5, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0090 : BasePool := (.node gPool6p50_pool50_part_0088
    gPool6p50_pool50_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0091 : BasePool := (.node gPool6p50_pool50_part_0087
    gPool6p50_pool50_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0092 : BasePool := (.node gPool6p50_pool50_part_0084
    gPool6p50_pool50_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0093 : BasePool := (.node gPool6p50_pool50_part_0077
    gPool6p50_pool50_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0094 : BasePool := (.leaf ⟨((-3455, 2156, -7192), (-5740,
    4345, 4060), (4840,
    6692, -319)), 4, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0095 : BasePool := (.leaf ⟨((1375, 1616, 7988), (4640,
    -6815, 580), (6700, 4388,
    -2041)), 4, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0096 : BasePool := (.node gPool6p50_pool50_part_0094
    gPool6p50_pool50_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0097 : BasePool := (.leaf ⟨((1025, -5912, -5684), (8200,
    641, 812), (-140, -5740,
    5945)), 4, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0098 : BasePool := (.leaf ⟨((-3935, 1868, -7024), (-4820,
    -6649, 932), (-5440, 4540, 4255)),
    4, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0099 : BasePool := (.node gPool6p50_pool50_part_0097
    gPool6p50_pool50_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0100 : BasePool := (.node gPool6p50_pool50_part_0096
    gPool6p50_pool50_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0101 : BasePool := (.leaf ⟨((575, -1124, -8168), (-860,
    8135, -1180), (8200, 932,
    449)), 4, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0102 : BasePool := (.leaf ⟨((-6815, -580, 4640), (2780,
    -7097, 3196), (3760, 4196, 6047)),
    4, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0103 : BasePool := (.node gPool6p50_pool50_part_0101
    gPool6p50_pool50_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0104 : BasePool := (.leaf ⟨((1495, 6440, -4960), (6040,
    2495, 5060), (5440, -4540,
    -4255)), 4, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0105 : BasePool := (.leaf ⟨((4749, -4050, 5418), (6210,
    5235, -1530), (-2682, 4950,
    6051)), 0, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0106 : BasePool := (.node gPool6p50_pool50_part_0104
    gPool6p50_pool50_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0107 : BasePool := (.node gPool6p50_pool50_part_0103
    gPool6p50_pool50_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0108 : BasePool := (.node gPool6p50_pool50_part_0100
    gPool6p50_pool50_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0109 : BasePool := (.leaf ⟨((4749, 2682, -6210), (-5418,
    6051,
    -1530), (4050, 4950, 5235)), 0, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0110 : BasePool := (.leaf ⟨((-1495, -4960, 6440), (-1568,
    6601,
    4720), (-7976, -368, -2135)), 1, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0111 : BasePool := (.node gPool6p50_pool50_part_0109
    gPool6p50_pool50_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0112 : BasePool := (.leaf ⟨((4729, 6700, -1028), (-6572,
    4225, -2696), (-1660, 2360, 7745)), 1, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0113 : BasePool := (.leaf ⟨((4865, 6440, -1780), (424,
    -2495,
    -7868), (-6668, 4540, -1799)), 1, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0114 : BasePool := (.node gPool6p50_pool50_part_0112
    gPool6p50_pool50_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0115 : BasePool := (.node gPool6p50_pool50_part_0111
    gPool6p50_pool50_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0116 : BasePool := (.leaf ⟨((-3935, 4820, 5440),
    (-1868, -6649, 4540), (7024, 932, 4255)), 3, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0117 : BasePool := (.leaf ⟨((5345, -1340, -6160), (28,
    -8071, 1780), (-6304, -1172, -5215)), 3, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0118 : BasePool := (.node gPool6p50_pool50_part_0116
    gPool6p50_pool50_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0119 : BasePool := (.leaf ⟨((3017, -5744, 5120),
    (6256, 5033, 1960), (-4480, 3160, 6185)), 3, 1, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0120 : BasePool := (.leaf ⟨((1183, -4480, 6844), (-2320,
    -6815, -4060), (7844, -1340, -2233)), 3, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0121 : BasePool := (.node gPool6p50_pool50_part_0119
    gPool6p50_pool50_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0122 : BasePool := (.node gPool6p50_pool50_part_0118
    gPool6p50_pool50_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0123 : BasePool := (.node gPool6p50_pool50_part_0115
    gPool6p50_pool50_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0124 : BasePool := (.node gPool6p50_pool50_part_0108
    gPool6p50_pool50_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0125 : BasePool := (.node gPool6p50_pool50_part_0093
    gPool6p50_pool50_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0126 : BasePool := (.node gPool6p50_pool50_part_0062
    gPool6p50_pool50_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0127 : BasePool := (.leaf ⟨((8183, -1160, 56), (200,
    1015,
    -8200), (1144, 8120, 1033)), 3, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0128 : BasePool := (.leaf ⟨((385, 6380, -5240), (-7660,
    2233, 2156), (3080, 4756, 6017)), 3, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0129 : BasePool := (.node gPool6p50_pool50_part_0127
    gPool6p50_pool50_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0130 : BasePool := (.leaf ⟨((1991, 4588, 6580), (-4820,
    -4735, 4760), (6412, -4984, 1535)), 4, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0131 : BasePool := (.leaf ⟨((-4031, -5800, 4292), (-4808,
    5825, 3356), (-5380, -860, -6215)), 4, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0132 : BasePool := (.node gPool6p50_pool50_part_0130
    gPool6p50_pool50_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0133 : BasePool := (.node gPool6p50_pool50_part_0129
    gPool6p50_pool50_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0134 : BasePool := (.leaf ⟨((-5281, 4780, 4192), (692,
    -4985, 6556), (6320, 4540, 2785)), 4, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0135 : BasePool := (.leaf ⟨((7169, -3020, -2792), (4108,
    4985, 5156), (-200, -5860, 5825)), 4, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0136 : BasePool := (.node gPool6p50_pool50_part_0134
    gPool6p50_pool50_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0137 : BasePool := (.leaf ⟨((4105, -1336, -7048), (7160,
    265, 4120), (-440, -8152, 1289)), 4, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0138 : BasePool := (.leaf ⟨((2335, 1856, -7708), (3760,
    6815, 2780), (6980, -4292, 1081)), 4, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0139 : BasePool := (.node gPool6p50_pool50_part_0137
    gPool6p50_pool50_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0140 : BasePool := (.node gPool6p50_pool50_part_0136
    gPool6p50_pool50_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0141 : BasePool := (.node gPool6p50_pool50_part_0133
    gPool6p50_pool50_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0142 : BasePool := (.leaf ⟨((3167, 5440, -5356), (-3760,
    -3935, -6220), (-6644, 4820, 967)),
    3, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0143 : BasePool := (.leaf ⟨((1337, 8020, -1484), (7060,
    -385, 4280), (4084, -1960, -6913)), 4, 2,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0144 : BasePool := (.node gPool6p50_pool50_part_0142
    gPool6p50_pool50_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0145 : BasePool := (.leaf ⟨((4985, 6100, 2500), (-4780,
    5503, -3896), (-4540, 904, 6847)), 4, 5,
    15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0146 : BasePool := (.leaf ⟨((-2717, -7790, -494), (-4750,
    1235, 6650), (-6194, 2470, -4883)), 1, 3, 0,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0147 : BasePool := (.node gPool6p50_pool50_part_0145
    gPool6p50_pool50_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0148 : BasePool := (.node gPool6p50_pool50_part_0144
    gPool6p50_pool50_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0149 : BasePool := (.leaf ⟨((-3325, 1102, -7486), (-4750,
    6061, 3002), (5890, 5510, -1805)),
    3, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0150 : BasePool := (.leaf ⟨((-5057, 1124, -6440), (-476,
    8057, 1780), (6520, 1460, -4865)), 3, 1, 8,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0151 : BasePool := (.node gPool6p50_pool50_part_0149
    gPool6p50_pool50_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0152 : BasePool := (.leaf ⟨((5985, 5472, 1596), (-4560,
    5985, -3420), (-3420, 1596, 7353)), 0, 5, 0,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0153 : BasePool := (.leaf ⟨((-4579, -6422, -2470), (2470,
    1235, -7790), (6422, -5054, 1235)), 3, 1, 0,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0154 : BasePool := (.node gPool6p50_pool50_part_0152
    gPool6p50_pool50_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0155 : BasePool := (.node gPool6p50_pool50_part_0151
    gPool6p50_pool50_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0156 : BasePool := (.node gPool6p50_pool50_part_0148
    gPool6p50_pool50_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0157 : BasePool := (.node gPool6p50_pool50_part_0141
    gPool6p50_pool50_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0158 : BasePool := (.leaf ⟨((893, 874, -8170), (4826,
    -6707,
    -190), (-6650,
    -4750, -1235)), 3, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0159 : BasePool := (.leaf ⟨((-265, -5720, -5960), (-7160,
    -2815, 3020), (-4120,
    5260, -4865)), 4, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0160 : BasePool := (.node gPool6p50_pool50_part_0158
    gPool6p50_pool50_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0161 : BasePool := (.leaf ⟨((5921, 3380, -4672), (4372,
    1735, 6796), (3760,
    -7340, -545)), 1, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0162 : BasePool := (.leaf ⟨((265, -1000, 8200), (4120,
    7127,
    736), (-7160, 4064,
    727)), 3, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0163 : BasePool := (.node gPool6p50_pool50_part_0161
    gPool6p50_pool50_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0164 : BasePool := (.node gPool6p50_pool50_part_0160
    gPool6p50_pool50_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0165 : BasePool := (.leaf ⟨((4169, 3520, 6208), (-6208,
    5335, 1144),
    (-3520, -5240, 5335)), 4, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0166 : BasePool := (.leaf ⟨((-185, -220, -8260), (6020,
    -5663, 16), (-5660,
    -6016, 287)), 4, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0167 : BasePool := (.node gPool6p50_pool50_part_0165
    gPool6p50_pool50_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0168 : BasePool := (.leaf ⟨((-3655, -116, -7412), (7060,
    2465, -3520), (2260,
    -7888, -991)), 4, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0169 : BasePool := (.leaf ⟨((-5795, 5510, 2090), (-190,
    2755, -7790), (-5890, -5510,
    -1805)), 4, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0170 : BasePool := (.node gPool6p50_pool50_part_0168
    gPool6p50_pool50_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0171 : BasePool := (.node gPool6p50_pool50_part_0167
    gPool6p50_pool50_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0172 : BasePool := (.node gPool6p50_pool50_part_0164
    gPool6p50_pool50_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0173 : BasePool := (.leaf ⟨((-5215, 6380, -640), (-3860,
    -2465,
    6880), (5120, 4640, 4535)), 1, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0174 : BasePool := (.leaf ⟨((6497, 4796, -1760), (2596,
    -647, 7820),
    (4400, -6700, -2015)), 2, 1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0175 : BasePool := (.node gPool6p50_pool50_part_0173
    gPool6p50_pool50_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0176 : BasePool := (.leaf ⟨((-7895, -1592, 1856), (2360,
    -3319,
    7192), (-640, 7400, 3625)), 2, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0177 : BasePool := (.leaf ⟨((-5575, 5860, 1700), (-4796,
    -2785, -6128),
    (-3772, -5120, 5279)), 3, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0178 : BasePool := (.node gPool6p50_pool50_part_0176
    gPool6p50_pool50_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0179 : BasePool := (.node gPool6p50_pool50_part_0175
    gPool6p50_pool50_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0180 : BasePool := (.leaf ⟨((-5695, -3944, 4508), (-1960,
    7105, 3740), (-5660, 1508, -5831)), 3, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0181 : BasePool := (.leaf ⟨((4423, 5764, -3940), (-164,
    -4577,
    -6880), (-6980, 3760, -2335)), 2, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0182 : BasePool := (.node gPool6p50_pool50_part_0180
    gPool6p50_pool50_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0183 : BasePool := (.leaf ⟨((-3629, -4522, 5890), (-5510,
    -2755, -5510), (4978, -6346, -1805)), 3, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0184 : BasePool := (.leaf ⟨((-2755, 4522, 6346), (-5510,
    3629, -4978), (-5510, -5890, 1805)), 4, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0185 : BasePool := (.node gPool6p50_pool50_part_0183
    gPool6p50_pool50_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0186 : BasePool := (.node gPool6p50_pool50_part_0182
    gPool6p50_pool50_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0187 : BasePool := (.node gPool6p50_pool50_part_0179
    gPool6p50_pool50_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0188 : BasePool := (.node gPool6p50_pool50_part_0172
    gPool6p50_pool50_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0189 : BasePool := (.node gPool6p50_pool50_part_0157
    gPool6p50_pool50_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0190 : BasePool := (.leaf ⟨((1495, -6440, 4960), (-6040,
    2495, 5060), (-5440, -4540, -4255)), 1, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0191 : BasePool := (.leaf ⟨((2335, -3760, 6980), (7280,
    -1865, -3440), (3140, 7120, 2785)), 4, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0192 : BasePool := (.node gPool6p50_pool50_part_0190
    gPool6p50_pool50_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0193 : BasePool := (.leaf ⟨((-4255, 4540, 5440), (-5060,
    2495, -6040), (-4960, -6440, 1495)), 4, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0194 : BasePool := (.leaf ⟨((-2425, -140, 7900), (5860,
    -5575, 1700), (5300, 6100, 1735)), 4, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0195 : BasePool := (.node gPool6p50_pool50_part_0193
    gPool6p50_pool50_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0196 : BasePool := (.node gPool6p50_pool50_part_0192
    gPool6p50_pool50_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0197 : BasePool := (.leaf ⟨((1485, 2946, -7578), (7470,
    2547, 2454), (3210, -7290, -2205)), 0, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0198 : BasePool := (.leaf ⟨((-5545, 1040, -6040), (-3760,
    5855, 4460), (4840, 5740, -3455)), 1, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0199 : BasePool := (.node gPool6p50_pool50_part_0197
    gPool6p50_pool50_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0200 : BasePool := (.leaf ⟨((1827, -7914, -1530), (7830,
    2115, -1590), (1914, -1098, 7965)), 0, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0201 : BasePool := (.leaf ⟨((-6381, 4950, 1758), (3210,
    1485, 7470), (4158, 6450, -3069)), 0, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0202 : BasePool := (.node gPool6p50_pool50_part_0200
    gPool6p50_pool50_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0203 : BasePool := (.node gPool6p50_pool50_part_0199
    gPool6p50_pool50_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0204 : BasePool := (.node gPool6p50_pool50_part_0196
    gPool6p50_pool50_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0205 : BasePool := (.leaf ⟨((6093, 3426, 4410), (-3870,
    -2115, 6990), (4026, -7218, 45)), 0,
    4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0206 : BasePool := (.leaf ⟨((-7511, -1400, -3152), (2552,
    2825, -7336), (2320, -7640, -2135)), 1, 3,
    8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0207 : BasePool := (.node gPool6p50_pool50_part_0205
    gPool6p50_pool50_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0208 : BasePool := (.leaf ⟨((-545, -8240, 340), (8128,
    -479,
    1420), (-1396, 428, 8135)), 1, 4, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0209 : BasePool := (.leaf ⟨((-2593, 4780, 6224), (7540,
    3335, 580), (-2176, 5860, -5407)), 3, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0210 : BasePool := (.node gPool6p50_pool50_part_0208
    gPool6p50_pool50_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0211 : BasePool := (.node gPool6p50_pool50_part_0207
    gPool6p50_pool50_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0212 : BasePool := (.leaf ⟨((-7585, 784, 3188), (-640,
    -8225, 500), (3220, 212, 7609)), 3, 6, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0213 : BasePool := (.leaf ⟨((4255, 5060, -4960), (-7076,
    3335, -2668), (368, 5620, 6049)), 4, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0214 : BasePool := (.node gPool6p50_pool50_part_0212
    gPool6p50_pool50_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0215 : BasePool := (.leaf ⟨((6599, 1540, 4732), (-868,
    8095,
    -1424), (-4900, 640, 6625)), 4, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0216 : BasePool := (.leaf ⟨((-4295, 2324, 6668), (140,
    -7775, 2800), (7060, 1568, 4001)), 4, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0217 : BasePool := (.node gPool6p50_pool50_part_0215
    gPool6p50_pool50_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0218 : BasePool := (.node gPool6p50_pool50_part_0214
    gPool6p50_pool50_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0219 : BasePool := (.node gPool6p50_pool50_part_0211
    gPool6p50_pool50_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0220 : BasePool := (.node gPool6p50_pool50_part_0204
    gPool6p50_pool50_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0221 : BasePool := (.leaf ⟨((6335, -4988, -1816), (5180,
    5191, 3812), (-1160, -4060,
    7105)), 3, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0222 : BasePool := (.leaf ⟨((-8105, -1240, 1040), (1240,
    -1345, 8060), (-1040, 8060, 1505)),
    4, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0223 : BasePool := (.node gPool6p50_pool50_part_0221
    gPool6p50_pool50_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0224 : BasePool := (.leaf ⟨((4131, -6030, -3858), (2670,
    -2835, 7290), (-6642, -4890,
    531)), 0, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0225 : BasePool := (.leaf ⟨((-6665, 4840, -680), (4456,
    5545, -4208), (-2008, -3760,
    -7081)), 1, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0226 : BasePool := (.node gPool6p50_pool50_part_0224
    gPool6p50_pool50_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0227 : BasePool := (.node gPool6p50_pool50_part_0223
    gPool6p50_pool50_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0228 : BasePool := (.leaf ⟨((-3455, 2156, 7192), (-5740,
    4345, -4060),
    (-4840, -6692, -319)), 3, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0229 : BasePool := (.leaf ⟨((-7895, -904, 2272), (-2440,
    3415, -7120),
    (-160, -7472, -3529)), 3, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0230 : BasePool := (.node gPool6p50_pool50_part_0228
    gPool6p50_pool50_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0231 : BasePool := (.leaf ⟨((-1505, -4060, 7040), (7556,
    -3335,
    -308), (2992, 6380, 4319)), 4, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0232 : BasePool := (.leaf ⟨((5345, -5732, -2624), (5060,
    1849, 6268),
    (-3760, -5660, 4705)), 4, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0233 : BasePool := (.node gPool6p50_pool50_part_0231
    gPool6p50_pool50_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0234 : BasePool := (.node gPool6p50_pool50_part_0230
    gPool6p50_pool50_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0235 : BasePool := (.node gPool6p50_pool50_part_0227
    gPool6p50_pool50_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0236 : BasePool := (.leaf ⟨((4705, -3440, 5860),
    (-3760, -7255, -1240), (5660, -1960, -5695)), 1, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0237 : BasePool := (.leaf ⟨((-1705, -6160, 5240),
    (-3472, -4279, -6160), (7304, -3472, -1705)), 1, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0238 : BasePool := (.node gPool6p50_pool50_part_0236
    gPool6p50_pool50_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0239 : BasePool := (.leaf ⟨((2951, -2132,
    7420), (-6100, 4225, 3640), (-4732, -6776, -65)), 4, 1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0240 : BasePool := (.leaf ⟨((-5569, 4120,
    -4508), (-5992, -4865, 2956), (-1180, 5260, 6265)), 4, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0241 : BasePool := (.node gPool6p50_pool50_part_0239
    gPool6p50_pool50_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0242 : BasePool := (.node gPool6p50_pool50_part_0238
    gPool6p50_pool50_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0243 : BasePool := (.leaf ⟨((-1025, 8200, 140), (5912,
    641,
    5740), (5684, 812, -5945)), 2, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0244 : BasePool := (.leaf ⟨((-3809,
    -2720, 6812), (7312, -2015, 3284), (580, 7540, 3335)), 2, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0245 : BasePool := (.node gPool6p50_pool50_part_0243
    gPool6p50_pool50_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0246 : BasePool := (.leaf ⟨((-4567,
    -6880, -344), (6880, -4535, -640), (344, -640, 8233)), 2, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0247 : BasePool := (.leaf ⟨((-4409, 5860,
    3812), (-388, -4705, 6784), (6980, 3440, 2785)), 2, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0248 : BasePool := (.node gPool6p50_pool50_part_0246
    gPool6p50_pool50_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0249 : BasePool := (.node gPool6p50_pool50_part_0245
    gPool6p50_pool50_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0250 : BasePool := (.node gPool6p50_pool50_part_0242
    gPool6p50_pool50_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0251 : BasePool := (.node gPool6p50_pool50_part_0235
    gPool6p50_pool50_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0252 : BasePool := (.node gPool6p50_pool50_part_0220
    gPool6p50_pool50_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0253 : BasePool := (.node gPool6p50_pool50_part_0189
    gPool6p50_pool50_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0254 : BasePool := (.node gPool6p50_pool50_part_0126
    gPool6p50_pool50_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0255 : BasePool := (.leaf ⟨((-3713, 7384, 20), (-3016,
    -1537, 7540), (6740, 3380,
    3385)), 2, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0256 : BasePool := (.leaf ⟨((3935, 1460, 7120), (6740,
    2297,
    -4196), (-2720, 7804, -97)),
    2, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0257 : BasePool := (.node gPool6p50_pool50_part_0255
    gPool6p50_pool50_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0258 : BasePool := (.leaf ⟨((4105, 7160, -440), (6392,
    -3881, -3520), (-3256, 1408,
    -7465)), 3, 4, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0259 : BasePool := (.leaf ⟨((-1015, -8120, 1160), (8200,
    -1033, -56), (200, 1144, 8183)),
    3, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0260 : BasePool := (.node gPool6p50_pool50_part_0258
    gPool6p50_pool50_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0261 : BasePool := (.node gPool6p50_pool50_part_0257
    gPool6p50_pool50_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0262 : BasePool := (.leaf ⟨((6583, 1856, -4640), (-1856,
    8033, 580), (4640, 580,
    6815)), 3, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0263 : BasePool := (.leaf ⟨((1501, -2318, 7790), (-1330,
    -7885, -2090), (8018, -874,
    -1805)), 2, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0264 : BasePool := (.node gPool6p50_pool50_part_0262
    gPool6p50_pool50_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0265 : BasePool := (.leaf ⟨((809, -1912, -8000), (-6280,
    -5335, 640), (-5312, 6016,
    -1975)), 2, 4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0266 : BasePool := (.leaf ⟨((7265, -3760, 1180), (-3104,
    -3935, 6572), (-2428, -6220,
    -4871)), 2, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0267 : BasePool := (.node gPool6p50_pool50_part_0265
    gPool6p50_pool50_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0268 : BasePool := (.node gPool6p50_pool50_part_0264
    gPool6p50_pool50_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0269 : BasePool := (.node gPool6p50_pool50_part_0261
    gPool6p50_pool50_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0270 : BasePool := (.leaf ⟨((2233, -4756, 6380), (6844,
    -2233,
    -4060), (4060, 6380, 3335)), 4, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0271 : BasePool := (.leaf ⟨((-6815, 4640, -580), (-4640,
    -6583, 1856),
    (580, 1856, 8033)), 4, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0272 : BasePool := (.node gPool6p50_pool50_part_0270
    gPool6p50_pool50_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0273 : BasePool := (.leaf ⟨((3667, -7106, 2090), (7106,
    2717, -3230),
    (2090, 3230, 7315)), 2, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0274 : BasePool := (.leaf ⟨((7105, -3740, 1960), (-4060,
    -7105, 1160), (1160,
    -1960, -7945)), 1, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0275 : BasePool := (.node gPool6p50_pool50_part_0273
    gPool6p50_pool50_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0276 : BasePool := (.node gPool6p50_pool50_part_0272
    gPool6p50_pool50_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0277 : BasePool := (.leaf ⟨((-1145, -4340, 6940), (860,
    6905,
    4460), (-8140, 1340, -505)), 1, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0278 : BasePool := (.leaf ⟨((2425, 5860, -5300), (-140,
    5575, 6100),
    (7900, -1700, 1735)), 1, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0279 : BasePool := (.node gPool6p50_pool50_part_0277
    gPool6p50_pool50_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0280 : BasePool := (.leaf ⟨((-3415, -7120, 2440), (-3760,
    3935,
    6220), (-6520, 1460, -4865)), 2, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0281 : BasePool := (.leaf ⟨((-6535, 20, -5060), (1540,
    -7865, -2020),
    (-4820, -2540, 6215)), 2, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0282 : BasePool := (.node gPool6p50_pool50_part_0280
    gPool6p50_pool50_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0283 : BasePool := (.node gPool6p50_pool50_part_0279
    gPool6p50_pool50_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0284 : BasePool := (.node gPool6p50_pool50_part_0276
    gPool6p50_pool50_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0285 : BasePool := (.node gPool6p50_pool50_part_0269
    gPool6p50_pool50_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0286 : BasePool := (.leaf ⟨((5855, 1040,
    5740), (3760, 5545, -4840), (-4460, 6040, 3455)), 2, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0287 : BasePool := (.leaf ⟨((-2135, 4720, 6440),
    (6160, 5215, -1780), (-5080, 4340, -4865)), 2, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0288 : BasePool := (.node gPool6p50_pool50_part_0286
    gPool6p50_pool50_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0289 : BasePool := (.leaf ⟨((-1375, 7360,
    -3500), (-4640, -3625, -5800), (-6700, 1000, 4735)), 4, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0290 : BasePool := (.leaf ⟨((-531, 7290,
    -3858), (-4890, 2835, 6030), (6642, 2670, 4131)), 0, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0291 : BasePool := (.node gPool6p50_pool50_part_0289
    gPool6p50_pool50_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0292 : BasePool := (.node gPool6p50_pool50_part_0288
    gPool6p50_pool50_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0293 : BasePool := (.leaf ⟨((-4105, -3160, -6440), (-440,
    -7295, 3860), (-7160, 2260, 3455)), 2, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0294 : BasePool := (.leaf ⟨((-3415, -2440, 7120), (6520,
    -4865, 1460), (3760, 6220, 3935)), 2, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0295 : BasePool := (.node gPool6p50_pool50_part_0293
    gPool6p50_pool50_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0296 : BasePool := (.leaf ⟨((4865, 3020, -5960), (5260,
    2815, 5720), (4120, -7160, -265)), 2, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0297 : BasePool := (.leaf ⟨((6625,
    -4640, 1700), (640, 3625, 7400), (-4900, -5800, 3265)), 2, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0298 : BasePool := (.node gPool6p50_pool50_part_0296
    gPool6p50_pool50_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0299 : BasePool := (.node gPool6p50_pool50_part_0295
    gPool6p50_pool50_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0300 : BasePool := (.node gPool6p50_pool50_part_0292
    gPool6p50_pool50_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0301 : BasePool := (.leaf ⟨((-1015, 8120, -1160), (4760,
    1535, 6580), (6680, 140, -4865)), 2, 0, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0302 : BasePool := (.leaf ⟨((8163, 834, 990), (-270,
    -5085,
    6510), (1266, -6462, -4995)), 0, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0303 : BasePool := (.node gPool6p50_pool50_part_0301
    gPool6p50_pool50_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0304 : BasePool := (.leaf ⟨((6525, -1350, 4890), (1914,
    -6723, -4410), (4698, 4614, -4995)), 0, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0305 : BasePool := (.leaf ⟨((7587, -666, 3210), (3270,
    2115,
    -7290), (-234, 7962, 2205)), 0, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0306 : BasePool := (.node gPool6p50_pool50_part_0304
    gPool6p50_pool50_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0307 : BasePool := (.node gPool6p50_pool50_part_0303
    gPool6p50_pool50_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0308 : BasePool := (.leaf ⟨((435, -8082, 1674), (-2610,
    -1725, -7650), (7830, -126, -2643)), 0, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0309 : BasePool := (.leaf ⟨((1485, -3210, -7470), (-4950,
    -6381, 1758), (-6450, 4158, -3069)), 0, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0310 : BasePool := (.node gPool6p50_pool50_part_0308
    gPool6p50_pool50_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0311 : BasePool := (.leaf ⟨((-5085, -270, 6510), (-5970,
    3501, -4518), (-2610, -7482, -2349)), 0, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0312 : BasePool := (.leaf ⟨((-435, 4698, 6786), (3510,
    -6045, 4410), (7470, 3114, -1677)), 0, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0313 : BasePool := (.node gPool6p50_pool50_part_0311
    gPool6p50_pool50_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0314 : BasePool := (.node gPool6p50_pool50_part_0310
    gPool6p50_pool50_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0315 : BasePool := (.node gPool6p50_pool50_part_0307
    gPool6p50_pool50_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0316 : BasePool := (.node gPool6p50_pool50_part_0300
    gPool6p50_pool50_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0317 : BasePool := (.node gPool6p50_pool50_part_0285
    gPool6p50_pool50_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0318 : BasePool := (.leaf ⟨((2925, -354, 7722), (7650,
    -1053, -2946), (1110,
    8190, -45)), 0, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0319 : BasePool := (.leaf ⟨((-1345, -1240, -8060), (1240,
    -8105, 1040), (-8060,
    -1040, 1505)), 2, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0320 : BasePool := (.node gPool6p50_pool50_part_0318
    gPool6p50_pool50_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0321 : BasePool := (.leaf ⟨((-6525, 4950, -1110), (1914,
    4077, 6930), (4698,
    5214, -4365)), 0, 1, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0322 : BasePool := (.leaf ⟨((-1341, 5862, -5670), (-6138,
    -4509, -3210), (-5370,
    3690, 5085)), 0, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0323 : BasePool := (.node gPool6p50_pool50_part_0321
    gPool6p50_pool50_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0324 : BasePool := (.node gPool6p50_pool50_part_0320
    gPool6p50_pool50_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0325 : BasePool := (.leaf ⟨((2115, 5970, 5310), (7794,
    -333,
    -2730),
    (-1758, 5706, -5715)), 0, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0326 : BasePool := (.leaf ⟨((5619, -5670, 2142), (5670,
    3885, -4590),
    (2142, 4590, 6531)), 0, 2, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0327 : BasePool := (.node gPool6p50_pool50_part_0325
    gPool6p50_pool50_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0328 : BasePool := (.leaf ⟨((-8211, -630, -702), (630,
    915,
    -8190),
    (702, -8190, -861)), 0, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0329 : BasePool := (.leaf ⟨((4323, -3870, 5886), (-6786,
    -435, 4698), (-1890,
    -7290, -3405)), 0, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0330 : BasePool := (.node gPool6p50_pool50_part_0328
    gPool6p50_pool50_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0331 : BasePool := (.node gPool6p50_pool50_part_0327
    gPool6p50_pool50_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0332 : BasePool := (.node gPool6p50_pool50_part_0324
    gPool6p50_pool50_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0333 : BasePool := (.leaf ⟨((-3699, -1218, 7290), (-7218,
    2349, -3270), (-1590, -7830, -2115)), 0, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0334 : BasePool := (.leaf ⟨((1245, 3690, -7290), (7974,
    -2157,
    270), (-1782, -7074, -3885)), 0, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0335 : BasePool := (.node gPool6p50_pool50_part_0333
    gPool6p50_pool50_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0336 : BasePool := (.leaf ⟨((-2495, -5060, 6040), (-2428,
    6521, 4460), (-7496, -428, -3455)), 1, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0337 : BasePool := (.leaf ⟨((-2687, -2516, -7400), (2516,
    -7687, 1700), (-7400, -1700, 3265)), 1, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0338 : BasePool := (.node gPool6p50_pool50_part_0336
    gPool6p50_pool50_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0339 : BasePool := (.node gPool6p50_pool50_part_0335
    gPool6p50_pool50_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0340 : BasePool := (.leaf ⟨((2519, 7592,
    -2080), (5720, -265, 5960), (5408, -3256, -5335)), 1, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0341 : BasePool := (.leaf ⟨((-7511, 1552,
    -3080), (-2320, -7735, 1760), (-2552, 2464, 7465)), 1, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0342 : BasePool := (.node gPool6p50_pool50_part_0340
    gPool6p50_pool50_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0343 : BasePool := (.leaf ⟨((1289,
    -3448, 7400), (-4280, -6665, -2360), (6952, -3464, -2825)), 1, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0344 : BasePool := (.leaf ⟨((1193,
    -976, 8120), (-8176, -343, 1160), (200, -8200, -1015)), 1, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0345 : BasePool := (.node gPool6p50_pool50_part_0343
    gPool6p50_pool50_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0346 : BasePool := (.node gPool6p50_pool50_part_0342
    gPool6p50_pool50_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0347 : BasePool := (.node gPool6p50_pool50_part_0339
    gPool6p50_pool50_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0348 : BasePool := (.node gPool6p50_pool50_part_0332
    gPool6p50_pool50_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0349 : BasePool := (.leaf ⟨((319, -1508, -8120), (-7900,
    -2425, 140), (-2408, 7756, -1535)), 1, 1, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0350 : BasePool := (.leaf ⟨((4087, -584, -7160), (3016,
    -7337, 2320), (-6520, -3760, -3415)), 1, 1, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0351 : BasePool := (.node gPool6p50_pool50_part_0349
    gPool6p50_pool50_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0352 : BasePool := (.leaf ⟨((3961, -3452, -6380), (1700,
    -6625, 4640), (-7052, -3536, -2465)), 1, 1,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0353 : BasePool := (.leaf ⟨((2297, -7804, 1460), (4196,
    -97,
    -7120), (6740, 2720, 3935)), 1, 1, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0354 : BasePool := (.node gPool6p50_pool50_part_0352
    gPool6p50_pool50_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0355 : BasePool := (.node gPool6p50_pool50_part_0351
    gPool6p50_pool50_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0356 : BasePool := (.leaf ⟨((5831, 4508, 3740), (5660,
    -5695, -1960), (1508, 3944, -7105)),
    1, 1, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0357 : BasePool := (.leaf ⟨((-5855, 3760, -4460), (3968,
    7199, 860), (4276, -1532, -6905)), 1, 1,
    20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0358 : BasePool := (.node gPool6p50_pool50_part_0356
    gPool6p50_pool50_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0359 : BasePool := (.leaf ⟨((-2233, 956, -7900), (6844,
    4417, -1400), (4060, -6920, -1985)), 1,
    1, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0360 : BasePool := (.leaf ⟨((-8201, 1000, 232), (232,
    3625,
    -7424), (-1000, -7360, -3625)), 1, 2, 8,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0361 : BasePool := (.node gPool6p50_pool50_part_0359
    gPool6p50_pool50_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0362 : BasePool := (.node gPool6p50_pool50_part_0358
    gPool6p50_pool50_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0363 : BasePool := (.node gPool6p50_pool50_part_0355
    gPool6p50_pool50_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0364 : BasePool := (.leaf ⟨((1289, -4120, -7048), (8152,
    265, 1336), (-440, -7160,
    4105)), 1, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0365 : BasePool := (.leaf ⟨((-4031, 580, 7192), (-7108,
    -1735, -3844), (1240, -8060,
    1345)), 1, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0366 : BasePool := (.node gPool6p50_pool50_part_0364
    gPool6p50_pool50_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0367 : BasePool := (.leaf ⟨((2849, -7660, 1232), (7732,
    2695, -1124), (640, 1540,
    8095)), 1, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0368 : BasePool := (.leaf ⟨((2297, 1460, -7804), (-6740,
    -3935, -2720), (-4196, 7120, 97)),
    1, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0369 : BasePool := (.node gPool6p50_pool50_part_0367
    gPool6p50_pool50_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0370 : BasePool := (.node gPool6p50_pool50_part_0366
    gPool6p50_pool50_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0371 : BasePool := (.leaf ⟨((5033, -1960, -6256), (-3160,
    6185, -4480), (5744,
    5120, 3017)), 1, 2, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0372 : BasePool := (.leaf ⟨((-7361, 220, -3752), (-3748,
    185, 7364), (280, 8260,
    -65)), 1, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0373 : BasePool := (.node gPool6p50_pool50_part_0371
    gPool6p50_pool50_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0374 : BasePool := (.leaf ⟨((-5279, -5120, 3772), (6128,
    -2785, 4796), (-1700, 5860,
    5575)), 1, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0375 : BasePool := (.leaf ⟨((-3625, -640, 7400), (1856,
    7895, 1592), (-7192, 2360,
    -3319)), 1, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0376 : BasePool := (.node gPool6p50_pool50_part_0374
    gPool6p50_pool50_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0377 : BasePool := (.node gPool6p50_pool50_part_0373
    gPool6p50_pool50_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0378 : BasePool := (.node gPool6p50_pool50_part_0370
    gPool6p50_pool50_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0379 : BasePool := (.node gPool6p50_pool50_part_0363
    gPool6p50_pool50_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0380 : BasePool := (.node gPool6p50_pool50_part_0348
    gPool6p50_pool50_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0381 : BasePool := (.node gPool6p50_pool50_part_0317
    gPool6p50_pool50_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0382 : BasePool := (.leaf ⟨((5695, 1960,
    -5660), (3944, -7105, 1508), (-4508, -3740, -5831)), 1, 3, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0383 : BasePool := (.leaf ⟨((-1535, -4760,
    6580), (4984, 4735, 4588), (-6412, 4820, 1991)), 1, 3, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0384 : BasePool := (.node gPool6p50_pool50_part_0382
    gPool6p50_pool50_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0385 : BasePool := (.leaf ⟨((7337, -3760,
    584), (-2320, -3415, 7160), (-3016, -6520, -4087)), 1, 3, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0386 : BasePool := (.leaf ⟨((377, 5564,
    -6100), (-3364, -5473, -5200), (-7540, 2720, 2015)), 1, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0387 : BasePool := (.node gPool6p50_pool50_part_0385
    gPool6p50_pool50_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0388 : BasePool := (.node gPool6p50_pool50_part_0384
    gPool6p50_pool50_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0389 : BasePool := (.leaf ⟨((-6713, -116, -4820), (-3316,
    -5887, 4760), (-3500, 5800, 4735)), 1, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0390 : BasePool := (.leaf ⟨((3871, 5572, 4720), (-6940,
    1145, 4340), (2272, -5996, 5215)), 1, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0391 : BasePool := (.node gPool6p50_pool50_part_0389
    gPool6p50_pool50_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0392 : BasePool := (.leaf ⟨((385, -4280, 7060), (8248,
    511,
    -140), (-364, 7052, 4295)), 1, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0393 : BasePool := (.leaf ⟨((-5761,
    -3052, -5080), (4820, -6535, -1540), (-3448, -4036, 6335)), 1, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0394 : BasePool := (.node gPool6p50_pool50_part_0392
    gPool6p50_pool50_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0395 : BasePool := (.node gPool6p50_pool50_part_0391
    gPool6p50_pool50_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0396 : BasePool := (.node gPool6p50_pool50_part_0388
    gPool6p50_pool50_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0397 : BasePool := (.leaf ⟨((-2495, -6440, 4540), (-7672,
    3071, 140), (-1796, -4172, -6905)), 1, 4, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0398 : BasePool := (.leaf ⟨((-2593, 6224, -4780), (-2176,
    -5407, -5860), (-7540, -580, 3335)), 1, 4, 10,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0399 : BasePool := (.node gPool6p50_pool50_part_0397
    gPool6p50_pool50_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0400 : BasePool := (.leaf ⟨((6049, -5132, 2320), (20,
    -3385,
    -7540), (5632, 5524, -2465)), 1, 4, 11,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0401 : BasePool := (.leaf ⟨((-599, 232, -8240), (-7400,
    3625, 640), (3632, 7424, -55)), 1, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0402 : BasePool := (.node gPool6p50_pool50_part_0400
    gPool6p50_pool50_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0403 : BasePool := (.node gPool6p50_pool50_part_0399
    gPool6p50_pool50_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0404 : BasePool := (.leaf ⟨((-5887, 116, -5800), (3316,
    -6713, -3500), (-4760, -4820, 4735)), 1, 4,
    20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0405 : BasePool := (.leaf ⟨((-575, 2104, 7972), (-2360,
    7615, -2180), (-7900, -2428, 71)), 1, 5, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0406 : BasePool := (.node gPool6p50_pool50_part_0404
    gPool6p50_pool50_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0407 : BasePool := (.leaf ⟨((-3455, -56, -7508), (-4840,
    6335, 2180), (5740, 5308, -2681)), 1, 5, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0408 : BasePool := (.leaf ⟨((575, 4232, 7076), (-5800,
    5249,
    -2668), (-5860, -4780, 3335)), 1, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0409 : BasePool := (.node gPool6p50_pool50_part_0407
    gPool6p50_pool50_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0410 : BasePool := (.node gPool6p50_pool50_part_0406
    gPool6p50_pool50_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0411 : BasePool := (.node gPool6p50_pool50_part_0403
    gPool6p50_pool50_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0412 : BasePool := (.node gPool6p50_pool50_part_0396
    gPool6p50_pool50_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0413 : BasePool := (.leaf ⟨((1985, 3620, 7160), (3100,
    6457,
    -4124), (-7400, 3676,
    193)), 1, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0414 : BasePool := (.leaf ⟨((2335, 7708, -1856), (-6980,
    1081, -4292), (-3760, 2780, 6815)),
    1, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0415 : BasePool := (.node gPool6p50_pool50_part_0413
    gPool6p50_pool50_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0416 : BasePool := (.leaf ⟨((-7745, -2696, -1028),
    (-2360,
    4225, 6700), (-1660, 6572,
    -4729)), 1, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0417 : BasePool := (.leaf ⟨((5215, -1172, 6304), (-1780,
    -8071, -28), (6160, -1340,
    -5345)), 1, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0418 : BasePool := (.node gPool6p50_pool50_part_0416
    gPool6p50_pool50_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0419 : BasePool := (.node gPool6p50_pool50_part_0415
    gPool6p50_pool50_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0420 : BasePool := (.leaf ⟨((-1985, 7900, -1400), (-4060,
    -2233, -6844),
    (-6920, -956, 4417)), 1, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0421 : BasePool := (.leaf ⟨((4255, -1628, -6896), (-5060,
    -6329, -1628),
    (-4960, 5060, -4255)), 1, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0422 : BasePool := (.node gPool6p50_pool50_part_0420
    gPool6p50_pool50_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0423 : BasePool := (.leaf ⟨((-3335, -2948, 6964), (580,
    7489, 3448),
    (-7540, 1880, -2815)), 1, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0424 : BasePool := (.leaf ⟨((5335, 3256, -5408), (5960,
    -265, 5720), (2080,
    -7592, -2519)), 1, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0425 : BasePool := (.node gPool6p50_pool50_part_0423
    gPool6p50_pool50_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0426 : BasePool := (.node gPool6p50_pool50_part_0422
    gPool6p50_pool50_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0427 : BasePool := (.node gPool6p50_pool50_part_0419
    gPool6p50_pool50_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0428 : BasePool := (.leaf ⟨((-3335, -7076, 2668), (5860,
    -575, 5800), (-4780, 4232, 5249)), 1, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0429 : BasePool := (.leaf ⟨((-6335, 4648, -2564), (4280,
    2111,
    -6748), (-3140, -6500, -4025)), 1, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0430 : BasePool := (.node gPool6p50_pool50_part_0428
    gPool6p50_pool50_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0431 : BasePool := (.leaf ⟨((2425, -140, -7900), (-7756,
    1535, -2408), (1508, 8120, 319)), 2, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0432 : BasePool := (.leaf ⟨((-6697, 4760, -896), (-4760,
    -6185,
    2720), (896, 2720, 7753)), 2, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0433 : BasePool := (.node gPool6p50_pool50_part_0431
    gPool6p50_pool50_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0434 : BasePool := (.node gPool6p50_pool50_part_0430
    gPool6p50_pool50_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0435 : BasePool := (.leaf ⟨((4031, -4540, 5608), (-4292,
    3655, 6044), (-5800, -5860, -575)), 2, 2, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0436 : BasePool := (.leaf ⟨((1961, -5800, -5552), (-4952,
    3625,
    -5536), (6320, 4640, -2615)), 2, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0437 : BasePool := (.node gPool6p50_pool50_part_0435
    gPool6p50_pool50_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0438 : BasePool := (.leaf ⟨((1697, 4820, 6496), (3020,
    -6535,
    4060), (7504, 1540, -3103)), 2, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0439 : BasePool := (.leaf ⟨((-1535, -140, 8120), (7756,
    2425, 1508),
    (-2408, 7900, -319)), 2, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0440 : BasePool := (.node gPool6p50_pool50_part_0438
    gPool6p50_pool50_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0441 : BasePool := (.node gPool6p50_pool50_part_0437
    gPool6p50_pool50_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0442 : BasePool := (.node gPool6p50_pool50_part_0434
    gPool6p50_pool50_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0443 : BasePool := (.node gPool6p50_pool50_part_0427
    gPool6p50_pool50_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0444 : BasePool := (.node gPool6p50_pool50_part_0412
    gPool6p50_pool50_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0445 : BasePool := (.leaf ⟨((-6815,
    4540, -1120), (-3364, -3385, 6748), (3248, 6020, 4639)), 2, 2, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0446 : BasePool := (.leaf ⟨((5249, 2360,
    5932), (-232, 7745, -2876), (-6380, 1660, 4985)), 2, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0447 : BasePool := (.node gPool6p50_pool50_part_0445
    gPool6p50_pool50_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0448 : BasePool := (.leaf ⟨((-1015,
    1160, -8120), (-7816, 2345, 1312), (2488, 7840, 809)), 2, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0449 : BasePool := (.leaf ⟨((-5191, -4060,
    -4988), (-3812, 7105, -1816), (5180, 1160, -6335)), 2, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0450 : BasePool := (.node gPool6p50_pool50_part_0448
    gPool6p50_pool50_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0451 : BasePool := (.node gPool6p50_pool50_part_0447
    gPool6p50_pool50_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0452 : BasePool := (.leaf ⟨((4343, 1880, -6776), (6440,
    2135, 4720), (2824, -7760, -343)), 2, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0453 : BasePool := (.leaf ⟨((5545, 3760, -4840), (-5456,
    55,
    -6208), (-2792, 7360, 2519)), 2, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0454 : BasePool := (.node gPool6p50_pool50_part_0452
    gPool6p50_pool50_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0455 : BasePool := (.leaf ⟨((7361, 1700, 3352), (3548,
    -5575, -4964), (1240, 5860, -5695)), 2, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0456 : BasePool := (.leaf ⟨((1889,
    -7120, 3748), (7648, 2785, 1436), (-2500, 3140, 7225)), 2, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0457 : BasePool := (.node gPool6p50_pool50_part_0455
    gPool6p50_pool50_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0458 : BasePool := (.node gPool6p50_pool50_part_0454
    gPool6p50_pool50_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0459 : BasePool := (.node gPool6p50_pool50_part_0451
    gPool6p50_pool50_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0460 : BasePool := (.leaf ⟨((673, -6740, 4736), (8140,
    -185,
    -1420), (1264, 4780, 6623)), 2, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0461 : BasePool := (.leaf ⟨((4417, -4100, -5656), (5380,
    6265, -340), (4456, -3500, 6017)), 2, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0462 : BasePool := (.node gPool6p50_pool50_part_0460
    gPool6p50_pool50_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0463 : BasePool := (.leaf ⟨((-4735, 2540, 6280), (2836,
    -6215, 4652), (6152, 4820, 2689)), 2, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0464 : BasePool := (.leaf ⟨((1537, 280, -8116), (-8120,
    -65,
    -1540), (-116, 8260, 263)), 2, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0465 : BasePool := (.node gPool6p50_pool50_part_0463
    gPool6p50_pool50_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0466 : BasePool := (.node gPool6p50_pool50_part_0462
    gPool6p50_pool50_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0467 : BasePool := (.leaf ⟨((-5249, 6040, -2068), (-232,
    2495, 7876), (6380, 5060, -1415)), 2, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0468 : BasePool := (.leaf ⟨((-1601, 1960, 7868), (-5432,
    5695, -2524), (-6020, -5660, 185)), 2, 3, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0469 : BasePool := (.node gPool6p50_pool50_part_0467
    gPool6p50_pool50_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0470 : BasePool := (.leaf ⟨((-287, 6016, 5660), (16,
    -5663,
    6020), (8260, 220, 185)), 2, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0471 : BasePool := (.leaf ⟨((-1,
    -7732, 2920), (8140, 505, 1340), (-1432, 2876, 7615)), 2, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0472 : BasePool := (.node gPool6p50_pool50_part_0470
    gPool6p50_pool50_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0473 : BasePool := (.node gPool6p50_pool50_part_0469
    gPool6p50_pool50_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0474 : BasePool := (.node gPool6p50_pool50_part_0466
    gPool6p50_pool50_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0475 : BasePool := (.node gPool6p50_pool50_part_0459
    gPool6p50_pool50_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0476 : BasePool := (.leaf ⟨((-3913, -16, -7280), (-6416,
    3913, 3440), (3440, 7280, -1865)), 2, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0477 : BasePool := (.leaf ⟨((6599, -4732, 1540), (4900,
    6625, -640), (-868, 1424, 8095)), 2, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0478 : BasePool := (.node gPool6p50_pool50_part_0476
    gPool6p50_pool50_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0479 : BasePool := (.leaf ⟨((-5033, -3056, -5800),
    (-4144,
    -4183, 5800), (-5080, 6440, 1015)), 2, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0480 : BasePool := (.leaf ⟨((-4735, -680, -6740), (6712,
    641, -4780), (916, -8212, 185)), 4, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0481 : BasePool := (.node gPool6p50_pool50_part_0479
    gPool6p50_pool50_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0482 : BasePool := (.node gPool6p50_pool50_part_0478
    gPool6p50_pool50_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0483 : BasePool := (.leaf ⟨((1537, 116, 8120), (-116,
    -8263,
    140), (8120, -140, -1535)), 4, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0484 : BasePool := (.leaf ⟨((-2143, 4876, -6320), (6124,
    -3193, -4540), (-5120, -5860, -2785)), 4, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0485 : BasePool := (.node gPool6p50_pool50_part_0483
    gPool6p50_pool50_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0486 : BasePool := (.leaf ⟨((-263, 116, -8260), (-8116,
    1537, 280), (1540, 8120, 65)), 4, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0487 : BasePool := (.leaf ⟨((-6017, 3080, -4756), (-5240,
    -385, 6380), (2156, 7660, 2233)), 4, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0488 : BasePool := (.node gPool6p50_pool50_part_0486
    gPool6p50_pool50_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0489 : BasePool := (.node gPool6p50_pool50_part_0485
    gPool6p50_pool50_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0490 : BasePool := (.node gPool6p50_pool50_part_0482
    gPool6p50_pool50_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0491 : BasePool := (.leaf ⟨((-5033, -5800, 3056), (-5080,
    1015, -6440), (4144, -5800,
    -4183)), 4, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0492 : BasePool := (.leaf ⟨((-2615, 7760, -1120), (7504,
    2135, -2728), (-2272, -1880,
    -7721)), 4, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0493 : BasePool := (.node gPool6p50_pool50_part_0491
    gPool6p50_pool50_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0494 : BasePool := (.leaf ⟨((-7615, 3160, 580), (-2824,
    -7295, 2668), (1532,
    2260, 7801)), 4, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0495 : BasePool := (.leaf ⟨((-5191, 4060, -4988), (3812,
    7105, 1816), (5180, -1160,
    -6335)), 4, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0496 : BasePool := (.node gPool6p50_pool50_part_0494
    gPool6p50_pool50_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0497 : BasePool := (.node gPool6p50_pool50_part_0493
    gPool6p50_pool50_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0498 : BasePool := (.leaf ⟨((4417, 1340, -6856), (-6020,
    -3385, -4540),
    (-3544, 7420, -833)), 4, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0499 : BasePool := (.leaf ⟨((-6649, 4540, -1868), (932,
    4255, 7024), (4820,
    5440, -3935)), 4, 3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0500 : BasePool := (.node gPool6p50_pool50_part_0498
    gPool6p50_pool50_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0501 : BasePool := (.leaf ⟨((-7807, -1400, -2324), (1960,
    1985, -7780),
    (1876, -7900, -1543)), 4, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0502 : BasePool := (.leaf ⟨((1183, -4480, -6844), (-2320,
    -6815, 4060),
    (-7844, 1340, -2233)), 4, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0503 : BasePool := (.node gPool6p50_pool50_part_0501
    gPool6p50_pool50_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0504 : BasePool := (.node gPool6p50_pool50_part_0500
    gPool6p50_pool50_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0505 : BasePool := (.node gPool6p50_pool50_part_0497
    gPool6p50_pool50_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0506 : BasePool := (.node gPool6p50_pool50_part_0490
    gPool6p50_pool50_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0507 : BasePool := (.node gPool6p50_pool50_part_0475
    gPool6p50_pool50_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0508 : BasePool := (.node gPool6p50_pool50_part_0444
    gPool6p50_pool50_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0509 : BasePool := (.node gPool6p50_pool50_part_0381
    gPool6p50_pool50_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p50_pool50_part_0510 : BasePool := (.node gPool6p50_pool50_part_0254
    gPool6p50_pool50_part_0509)

/-- Generated certificate root. -/
noncomputable def pool50 : BasePool := gPool6p50_pool50_part_0510

theorem pool50_ok : poolValid 19 29 dirs19 dirs29 pool50 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
