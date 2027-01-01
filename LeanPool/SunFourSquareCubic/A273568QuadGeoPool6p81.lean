/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p81 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool81` for the quad geo pool6p81 case. -/
noncomputable abbrev gPool6p81_pool81_part_0000 : BasePool := (.leaf ⟨((1495, 7976, -1568), (-6440,
    2135, 4720), (4960, 368, 6601)), 3, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0001 : BasePool := (.leaf ⟨((6359, 1288, 5120), (-3080,
    7415,
    1960), (-4288, -3416, 6185)), 3, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0002 : BasePool := (.node gPool6p81_pool81_part_0000
    gPool6p81_pool81_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0003 : BasePool := (.leaf ⟨((4735, -5800, -3500), (-5960,
    -1537, -5516), (3220, 5684, -5063)), 3, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0004 : BasePool := (.leaf ⟨((-2681, -6092, 4900), (7340,
    -3745,
    -640), (2692, 4144, 6625)), 1, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0005 : BasePool := (.node gPool6p81_pool81_part_0003
    gPool6p81_pool81_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0006 : BasePool := (.node gPool6p81_pool81_part_0002
    gPool6p81_pool81_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0007 : BasePool := (.leaf ⟨((-5855, 1312, -5684),
    (-1040, -8159, -812), (-5740, 140, 5945)), 1, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0008 : BasePool := (.leaf ⟨((-3455, 7084, 2488), (3860,
    4025, -6100), (-6440, -1388, -4991)), 1, 6, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0009 : BasePool := (.node gPool6p81_pool81_part_0007
    gPool6p81_pool81_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0010 : BasePool := (.leaf ⟨((-1375, -2848, -7636),
    (400, 7711, -2948), (8140, -860, -1145)), 1, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0011 : BasePool := (.leaf ⟨((7155, -354, -4122), (2610,
    -6003, 5046), (-3210, -5670, -5085)), 0, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0012 : BasePool := (.node gPool6p81_pool81_part_0010
    gPool6p81_pool81_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0013 : BasePool := (.node gPool6p81_pool81_part_0009
    gPool6p81_pool81_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0014 : BasePool := (.node gPool6p81_pool81_part_0006
    gPool6p81_pool81_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0015 : BasePool := (.leaf ⟨((2681,
    -4900, 6092), (-2692, -6625, -4144), (7340, -640, -3745)), 1, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0016 : BasePool := (.leaf ⟨((8033, 860,
    -1744), (580, -8135, -1340), (-1856, 1180, -7967)), 1, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0017 : BasePool := (.node gPool6p81_pool81_part_0015
    gPool6p81_pool81_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0018 : BasePool := (.leaf ⟨((5249,
    2360, -5932), (-232, 7745, 2876), (6380, -1660, 4985)), 1, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0019 : BasePool := (.leaf ⟨((-673, -6100,
    -5536), (3020, 4985, -5860), (7664, -2500, 1823)), 1, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0020 : BasePool := (.node gPool6p81_pool81_part_0018
    gPool6p81_pool81_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0021 : BasePool := (.node gPool6p81_pool81_part_0017
    gPool6p81_pool81_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0022 : BasePool := (.leaf ⟨((-1015, 6440, -5080), (3944,
    -4105, -5992), (-7192, -3160, -2569)), 1, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0023 : BasePool := (.leaf ⟨((-4985, -6380, 1660), (-1100,
    -1247, -8096), (6500, -5104, -97)), 1, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0024 : BasePool := (.node gPool6p81_pool81_part_0022
    gPool6p81_pool81_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0025 : BasePool := (.leaf ⟨((2615, -3760, -6880), (-6320,
    -5303, 496), (-4640, 5104, -4553)), 1, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0026 : BasePool := (.leaf ⟨((1345, -5828, 5704), (-8060,
    -71, 1828), (-1240, -5860, -5695)), 1, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0027 : BasePool := (.node gPool6p81_pool81_part_0025
    gPool6p81_pool81_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0028 : BasePool := (.node gPool6p81_pool81_part_0024
    gPool6p81_pool81_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0029 : BasePool := (.node gPool6p81_pool81_part_0021
    gPool6p81_pool81_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0030 : BasePool := (.node gPool6p81_pool81_part_0014
    gPool6p81_pool81_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0031 : BasePool := (.leaf ⟨((-7735, -2800, 800), (1040,
    -4777, -6664), (2720, -6136,
    4823)), 1, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0032 : BasePool := (.leaf ⟨((7105, 472, -4196), (-1160,
    -7679, -2828), (-4060, 3020,
    -6535)), 1, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0033 : BasePool := (.node gPool6p81_pool81_part_0031
    gPool6p81_pool81_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0034 : BasePool := (.leaf ⟨((-7945, -2104, 872), (-1160,
    1015, -8120), (1960,
    -7928, -1271)), 1, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0035 : BasePool := (.leaf ⟨((-1697, -8000, 1196), (5200,
    -2015, -6100), (6196,
    -500, 5447)), 2, 3, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0036 : BasePool := (.node gPool6p81_pool81_part_0034
    gPool6p81_pool81_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0037 : BasePool := (.node gPool6p81_pool81_part_0033
    gPool6p81_pool81_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0038 : BasePool := (.leaf ⟨((4039, -3020, 6548), (6452,
    4865,
    -1736), (-3220, 5960, 4735)), 2, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0039 : BasePool := (.leaf ⟨((3455, -4840, 5740), (-7192,
    -319,
    4060), (-2156, -6692, -4345)), 2, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0040 : BasePool := (.node gPool6p81_pool81_part_0038
    gPool6p81_pool81_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0041 : BasePool := (.leaf ⟨((-2465, 7060, -3520), (7540,
    3193, 1124), (2320, -2876, -7393)), 2, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0042 : BasePool := (.leaf ⟨((-1015, 1160, -8120), (-8200,
    -343,
    976), (-200, 8176, 1193)), 2, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0043 : BasePool := (.node gPool6p81_pool81_part_0041
    gPool6p81_pool81_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0044 : BasePool := (.node gPool6p81_pool81_part_0040
    gPool6p81_pool81_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0045 : BasePool := (.node gPool6p81_pool81_part_0037
    gPool6p81_pool81_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0046 : BasePool := (.leaf ⟨((1193, -2960,
    -7624), (-7120, 3415, -2440), (4024, 6920, -2057)), 3, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0047 : BasePool := (.leaf ⟨((-4295, -7060,
    -140), (364, -385, 8248), (-7052, 4280, 511)), 3, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0048 : BasePool := (.node gPool6p81_pool81_part_0046
    gPool6p81_pool81_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0049 : BasePool := (.leaf ⟨((3625, 7424,
    232), (640, -55, -8240), (-7400, 3632, -599)), 3, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0050 : BasePool := (.leaf ⟨((-5335, 3256, 5408),
    (5960, 265, 5720), (2080, 7592, -2519)), 3, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0051 : BasePool := (.node gPool6p81_pool81_part_0049
    gPool6p81_pool81_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0052 : BasePool := (.node gPool6p81_pool81_part_0048
    gPool6p81_pool81_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0053 : BasePool := (.leaf ⟨((-6185, -4480,
    3160), (5120, -3017, 5744), (-1960, 6256, 5033)), 3, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0054 : BasePool := (.leaf ⟨((1705, 1784, 7888),
    (-7160, -3415, 2320), (3760, -7312, 841)), 3, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0055 : BasePool := (.node gPool6p81_pool81_part_0053
    gPool6p81_pool81_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0056 : BasePool := (.leaf ⟨((1145, 8140, -860),
    (692, 769, 8200), (8156, -1208, -575)), 4, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0057 : BasePool := (.leaf ⟨((-809, 5312, -6280), (-8000,
    -1975, -640), (-1912, 6016, 5335)), 4, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0058 : BasePool := (.node gPool6p81_pool81_part_0056
    gPool6p81_pool81_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0059 : BasePool := (.node gPool6p81_pool81_part_0055
    gPool6p81_pool81_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0060 : BasePool := (.node gPool6p81_pool81_part_0052
    gPool6p81_pool81_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0061 : BasePool := (.node gPool6p81_pool81_part_0045
    gPool6p81_pool81_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0062 : BasePool := (.node gPool6p81_pool81_part_0030
    gPool6p81_pool81_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0063 : BasePool := (.leaf ⟨((-4183, -6056, 3760), (344,
    4183, 7120), (-7120, 3760, -1865)), 4, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0064 : BasePool := (.leaf ⟨((-3335, -6964, 2948), (7540,
    -2815, 1880), (-580, 3448, 7489)), 4, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0065 : BasePool := (.node gPool6p81_pool81_part_0063
    gPool6p81_pool81_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0066 : BasePool := (.leaf ⟨((4345, -2884, -6412), (-1540,
    -7745, 2440), (-6860, -88, -4609)), 4, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0067 : BasePool := (.leaf ⟨((479, -7840, -2572), (-7472,
    -1505, 3196), (-3500, 2140, -7175)), 1, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0068 : BasePool := (.node gPool6p81_pool81_part_0066
    gPool6p81_pool81_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0069 : BasePool := (.node gPool6p81_pool81_part_0065
    gPool6p81_pool81_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0070 : BasePool := (.leaf ⟨((1927, -140, -8036), (-3220,
    -7585, -640), (-7364, 3280, -1823)), 1, 3, 19,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0071 : BasePool := (.leaf ⟨((-1735, -7900, 1700), (-1700,
    -1343, -7976), (7900, -2024, -1343)), 1, 6, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0072 : BasePool := (.node gPool6p81_pool81_part_0070
    gPool6p81_pool81_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0073 : BasePool := (.leaf ⟨((-599, 232, 8240), (-7400,
    3625,
    -640), (-3632, -7424, -55)), 2, 4, 19,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0074 : BasePool := (.leaf ⟨((-4865, 5992, 2956), (4120,
    5569, -4508), (-5260, -1180, -6265)), 1, 5, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0075 : BasePool := (.node gPool6p81_pool81_part_0073
    gPool6p81_pool81_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0076 : BasePool := (.node gPool6p81_pool81_part_0072
    gPool6p81_pool81_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0077 : BasePool := (.node gPool6p81_pool81_part_0069
    gPool6p81_pool81_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0078 : BasePool := (.leaf ⟨((2047, -5620, 5704), (7540,
    3335, 580), (-2696, 5060,
    5953)), 3, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0079 : BasePool := (.leaf ⟨((2015, 5200, -6100), (-2720,
    -5473, -5564), (-7540, 3364, 377)),
    3, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0080 : BasePool := (.node gPool6p81_pool81_part_0078
    gPool6p81_pool81_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0081 : BasePool := (.leaf ⟨((1865, -7888, 1616), (-7120,
    -841, 4112), (-3760, -2320,
    -6985)), 1, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0082 : BasePool := (.leaf ⟨((2465, 3188, -7216), (-6380,
    -3641, -3788), (-4640, 6700,
    1375)), 1, 5, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0083 : BasePool := (.node gPool6p81_pool81_part_0081
    gPool6p81_pool81_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0084 : BasePool := (.node gPool6p81_pool81_part_0080
    gPool6p81_pool81_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0085 : BasePool := (.leaf ⟨((-2825, 4504, -6328), (-7640,
    -2825, 1400),
    (-1400, 6328, 5129)), 2, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0086 : BasePool := (.leaf ⟨((2401, -7900, -368), (7868,
    2425, -724), (800,
    -140, 8225)), 3, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0087 : BasePool := (.node gPool6p81_pool81_part_0085
    gPool6p81_pool81_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0088 : BasePool := (.leaf ⟨((8095, 1436, -848), (1660,
    -6535, 4780), (160,
    -4852, -6689)), 3, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0089 : BasePool := (.leaf ⟨((-1567, -7844, 2080), (-7556,
    2183, 2540), (-2960,
    -1420, -7585)), 4, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0090 : BasePool := (.node gPool6p81_pool81_part_0088
    gPool6p81_pool81_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0091 : BasePool := (.node gPool6p81_pool81_part_0087
    gPool6p81_pool81_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0092 : BasePool := (.node gPool6p81_pool81_part_0084
    gPool6p81_pool81_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0093 : BasePool := (.node gPool6p81_pool81_part_0077
    gPool6p81_pool81_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0094 : BasePool := (.leaf ⟨((-6217, 256, 5440),
    (-256, 8233, -680), (-5440, -680, -6185)), 4, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0095 : BasePool := (.leaf ⟨((-1735, -7900, 1700),
    (-8060, 1567, -944), (580, -1856, -8033)), 1, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0096 : BasePool := (.node gPool6p81_pool81_part_0094
    gPool6p81_pool81_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0097 : BasePool := (.leaf ⟨((-1015, 3944,
    -7192), (6440, -4105, -3160), (-5080, -5992, -2569)), 1, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0098 : BasePool := (.leaf ⟨((3625, 6304,
    3928), (-4640, 5335, -4280), (-5800, -328, 5879)), 1, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0099 : BasePool := (.node gPool6p81_pool81_part_0097
    gPool6p81_pool81_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0100 : BasePool := (.node gPool6p81_pool81_part_0096
    gPool6p81_pool81_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0101 : BasePool := (.leaf ⟨((-5945, 3556, -4508), (4060,
    -1985, -6920), (-4060, -7192, -319)), 1, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0102 : BasePool := (.leaf ⟨((7105, -3944, -1508), (3640,
    4225, 6100), (-2140, -5908, 5369)), 1, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0103 : BasePool := (.node gPool6p81_pool81_part_0101
    gPool6p81_pool81_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0104 : BasePool := (.leaf ⟨((-7225, -1100, -3860), (1012,
    -8191, 440), (-3884, -88, 7295)), 4, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0105 : BasePool := (.leaf ⟨((6017, 3500, -4456), (-340,
    -6265, -5380), (-5656, 4100, -4417)), 1, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0106 : BasePool := (.node gPool6p81_pool81_part_0104
    gPool6p81_pool81_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0107 : BasePool := (.node gPool6p81_pool81_part_0103
    gPool6p81_pool81_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0108 : BasePool := (.node gPool6p81_pool81_part_0100
    gPool6p81_pool81_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0109 : BasePool := (.leaf ⟨((-5887, -4084, 4120), (-5684,
    2887, -5260), (1160, -6580, -4865)), 2,
    4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0110 : BasePool := (.leaf ⟨((-2345, 1312, -7816), (-7840,
    809, 2488), (1160, 8120, 1015)), 2, 6, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0111 : BasePool := (.node gPool6p81_pool81_part_0109
    gPool6p81_pool81_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0112 : BasePool := (.leaf ⟨((-2335, 6880, -3940), (5648,
    -1439, -5860), (-5564, -4348, -4295)), 3,
    4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0113 : BasePool := (.leaf ⟨((-3193, 6124, -4540), (4876,
    -2143, -6320), (-5860, -5120, -2785)), 3, 4,
    4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0114 : BasePool := (.node gPool6p81_pool81_part_0112
    gPool6p81_pool81_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0115 : BasePool := (.node gPool6p81_pool81_part_0111
    gPool6p81_pool81_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0116 : BasePool := (.leaf ⟨((-1145, 860, 8140), (-2948,
    -7711, 400), (7636, -2848, 1375)),
    3, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0117 : BasePool := (.leaf ⟨((4985, -692, -6556), (-4780,
    5281, -4192), (4540, 6320, 2785)), 3, 5,
    13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0118 : BasePool := (.node gPool6p81_pool81_part_0116
    gPool6p81_pool81_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0119 : BasePool := (.leaf ⟨((-4345, -5348, -4564),
    (-1540,
    -4511, 6752), (-6860, 4400, 1375)),
    3, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0120 : BasePool := (.leaf ⟨((3935, 592, 7244), (-2720,
    -7519, 2092), (6740, -3380, -3385)), 3, 6,
    19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0121 : BasePool := (.node gPool6p81_pool81_part_0119
    gPool6p81_pool81_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0122 : BasePool := (.node gPool6p81_pool81_part_0118
    gPool6p81_pool81_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0123 : BasePool := (.node gPool6p81_pool81_part_0115
    gPool6p81_pool81_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0124 : BasePool := (.node gPool6p81_pool81_part_0108
    gPool6p81_pool81_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0125 : BasePool := (.node gPool6p81_pool81_part_0093
    gPool6p81_pool81_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0126 : BasePool := (.node gPool6p81_pool81_part_0062
    gPool6p81_pool81_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0127 : BasePool := (.leaf ⟨((-2113, -5060, 6184),
    (-1660, 6535, 4780), (-7816, -20, -2687)), 4, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0128 : BasePool := (.leaf ⟨((6185, -4480, -3160),
    (5120, 3017, 5744), (-1960, -6256, 5033)), 1, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0129 : BasePool := (.node gPool6p81_pool81_part_0127
    gPool6p81_pool81_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0130 : BasePool := (.leaf ⟨((-7465, -3080,
    -1760), (2552, -7511, 2320), (-2464, 1552, 7735)), 4, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0131 : BasePool := (.leaf ⟨((-4365, -3006,
    -6342), (-5970, 5517, 1494), (3690, 5370, -5085)), 0, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0132 : BasePool := (.node gPool6p81_pool81_part_0130
    gPool6p81_pool81_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0133 : BasePool := (.node gPool6p81_pool81_part_0129
    gPool6p81_pool81_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0134 : BasePool := (.leaf ⟨((-4343, -3976, 5800), (5176,
    2807, 5800), (-4760, 6680, 1015)), 3, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0135 : BasePool := (.leaf ⟨((2785, 5860, 5120), (-4540,
    -3193, 6124), (6320, -4876, 2143)), 2, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0136 : BasePool := (.node gPool6p81_pool81_part_0134
    gPool6p81_pool81_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0137 : BasePool := (.leaf ⟨((-3335, 2668, 7076), (4780,
    -5249, 4232), (5860, 5800, 575)), 2, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0138 : BasePool := (.leaf ⟨((-5335,
    4280, 4640), (5240, -385, 6380), (3520, 7060, -2465)), 1, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0139 : BasePool := (.node gPool6p81_pool81_part_0137
    gPool6p81_pool81_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0140 : BasePool := (.node gPool6p81_pool81_part_0136
    gPool6p81_pool81_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0141 : BasePool := (.node gPool6p81_pool81_part_0133
    gPool6p81_pool81_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0142 : BasePool := (.leaf ⟨((-1025, 1000, 8140), (8200,
    265,
    1000), (-140, 8200, -1025)), 1, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0143 : BasePool := (.leaf ⟨((5945, -5740, 140), (-812,
    -641,
    8200), (-5684, -5912, -1025)), 1, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0144 : BasePool := (.node gPool6p81_pool81_part_0142
    gPool6p81_pool81_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0145 : BasePool := (.leaf ⟨((2015, 2720, -7540), (7312,
    -3809, 580), (-3284, -6812, -3335)), 1, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0146 : BasePool := (.leaf ⟨((2887, -3884, 6700), (-7316,
    -3713, 1000), (2540, -6280, -4735)), 1, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0147 : BasePool := (.node gPool6p81_pool81_part_0145
    gPool6p81_pool81_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0148 : BasePool := (.node gPool6p81_pool81_part_0144
    gPool6p81_pool81_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0149 : BasePool := (.leaf ⟨((5855, 1040, -5740), (1312,
    -8159, -140), (-5684, -812, -5945)), 1, 1, 19,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0150 : BasePool := (.leaf ⟨((1735, 4372, 6796), (3380,
    5921,
    -4672), (-7340, 3760, -545)), 1, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0151 : BasePool := (.node gPool6p81_pool81_part_0149
    gPool6p81_pool81_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0152 : BasePool := (.leaf ⟨((-4705, -388, -6784), (-5860,
    4409, 3812), (3440, 6980, -2785)), 1, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0153 : BasePool := (.leaf ⟨((7585, -2192, -2444), (-2080,
    -7969, 692), (-2540, -20, -7865)), 1, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0154 : BasePool := (.node gPool6p81_pool81_part_0152
    gPool6p81_pool81_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0155 : BasePool := (.node gPool6p81_pool81_part_0151
    gPool6p81_pool81_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0156 : BasePool := (.node gPool6p81_pool81_part_0148
    gPool6p81_pool81_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0157 : BasePool := (.node gPool6p81_pool81_part_0141
    gPool6p81_pool81_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0158 : BasePool := (.leaf ⟨((-6625, -2428, 4304), (-1700,
    7879, 1828), (-4640, 580,
    -6815)), 1, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0159 : BasePool := (.leaf ⟨((-3487, -2020, 7216), (5380,
    -6215, 860), (5216, 5060, 3937)),
    2, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0160 : BasePool := (.node gPool6p81_pool81_part_0158
    gPool6p81_pool81_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0161 : BasePool := (.leaf ⟨((-1375, 596, 8128), (8140,
    505,
    1340), (-400, 8228, -671)), 2,
    5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0162 : BasePool := (.leaf ⟨((377, 580, -8236), (-7780,
    2785,
    -160), (2764, 7760, 673)), 3, 3, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0163 : BasePool := (.node gPool6p81_pool81_part_0161
    gPool6p81_pool81_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0164 : BasePool := (.node gPool6p81_pool81_part_0160
    gPool6p81_pool81_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0165 : BasePool := (.leaf ⟨((-6905, -3052, 3364), (4340,
    -6239, 3248), (1340, 4480, 6815)),
    3, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0166 : BasePool := (.leaf ⟨((1975, 5312, 6016), (8000,
    -809,
    -1912), (-640, 6280, -5335)), 3, 5,
    18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0167 : BasePool := (.node gPool6p81_pool81_part_0165
    gPool6p81_pool81_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0168 : BasePool := (.leaf ⟨((-6185, -448, 5464), (-4480,
    5161, -4648), (-3160, -6440, -4105)),
    3, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0169 : BasePool := (.leaf ⟨((1505, 7840, 2140), (7472,
    -479,
    -3500), (-3196, 2572, -7175)), 4, 1,
    9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0170 : BasePool := (.node gPool6p81_pool81_part_0168
    gPool6p81_pool81_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0171 : BasePool := (.node gPool6p81_pool81_part_0167
    gPool6p81_pool81_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0172 : BasePool := (.node gPool6p81_pool81_part_0164
    gPool6p81_pool81_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0173 : BasePool := (.leaf ⟨((-5417, 4544, 4280), (1856,
    6583, -4640), (-5960,
    -2080, -5335)), 4, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0174 : BasePool := (.leaf ⟨((-1697, 8000, 1196), (-5200,
    -2015, 6100), (6196, 500,
    5447)), 4, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0175 : BasePool := (.node gPool6p81_pool81_part_0173
    gPool6p81_pool81_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0176 : BasePool := (.leaf ⟨((-5945, 3332, 4676), (-4060,
    -7199, -32), (4060, -2320,
    6815)), 4, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0177 : BasePool := (.leaf ⟨((-1975, -3968, 6976), (3200,
    6199, 4432), (-7360, 3760, 55)),
    4, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0178 : BasePool := (.node gPool6p81_pool81_part_0176
    gPool6p81_pool81_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0179 : BasePool := (.node gPool6p81_pool81_part_0175
    gPool6p81_pool81_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0180 : BasePool := (.leaf ⟨((2047, 5620, 5704), (-7540,
    3335, -580), (-2696, -5060,
    5953)), 1, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0181 : BasePool := (.leaf ⟨((3385, 3364, -6748), (-4540,
    6815, 1120), (6020, 3248, 4639)),
    2, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0182 : BasePool := (.node gPool6p81_pool81_part_0180
    gPool6p81_pool81_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0183 : BasePool := (.leaf ⟨((-4865, 3020, 5960), (140,
    7417,
    -3644), (-6680, -2044, -4417)),
    4, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0184 : BasePool := (.leaf ⟨((4735, 5960, -3220), (-5800,
    1537, -5684), (-3500, 5516, 5063)), 4, 5,
    14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0185 : BasePool := (.node gPool6p81_pool81_part_0183
    gPool6p81_pool81_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0186 : BasePool := (.node gPool6p81_pool81_part_0182
    gPool6p81_pool81_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0187 : BasePool := (.node gPool6p81_pool81_part_0179
    gPool6p81_pool81_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0188 : BasePool := (.node gPool6p81_pool81_part_0172
    gPool6p81_pool81_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0189 : BasePool := (.node gPool6p81_pool81_part_0157
    gPool6p81_pool81_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0190 : BasePool := (.leaf ⟨((479, 7840, -2572), (7472,
    -1505,
    -3196), (-3500, -2140, -7175)), 3, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0191 : BasePool := (.leaf ⟨((-1849, 3020, -7468), (7732,
    2815,
    -776), (2260, -7160, -3455)), 1, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0192 : BasePool := (.node gPool6p81_pool81_part_0190
    gPool6p81_pool81_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0193 : BasePool := (.leaf ⟨((1505, 2140, 7840), (-8068,
    1351, 1180), (-976, -7868, 2335)), 4, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0194 : BasePool := (.leaf ⟨((545, -7340, -3760), (6796,
    -1735,
    4372), (-4672, -3380, 5921)), 3, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0195 : BasePool := (.node gPool6p81_pool81_part_0193
    gPool6p81_pool81_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0196 : BasePool := (.node gPool6p81_pool81_part_0192
    gPool6p81_pool81_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0197 : BasePool := (.leaf ⟨((-1145, -860, 8140),
    (2948, -7711, -400), (7636, 2848, 1375)), 1, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0198 : BasePool := (.leaf ⟨((5153, 4304, 4820), (-6304,
    4703, 2540), (-1420, -5260, 6215)), 1, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0199 : BasePool := (.node gPool6p81_pool81_part_0197
    gPool6p81_pool81_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0200 : BasePool := (.leaf ⟨((2785, 3520, 6940),
    (-7120, 4127, 764), (-3140, -6236, 4423)), 1, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0201 : BasePool := (.leaf ⟨((-3265, 6628, 3704), (7580,
    3079, 1172), (-440, 3860, -7295)), 3, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0202 : BasePool := (.node gPool6p81_pool81_part_0200
    gPool6p81_pool81_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0203 : BasePool := (.node gPool6p81_pool81_part_0199
    gPool6p81_pool81_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0204 : BasePool := (.node gPool6p81_pool81_part_0196
    gPool6p81_pool81_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0205 : BasePool := (.leaf ⟨((7895, 2360,
    640), (1592, -3319, -7400), (-1856, 7192, -3625)), 2, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0206 : BasePool := (.leaf ⟨((575, 5608, 6044),
    (5800, 4031, -4292), (-5860, 4540, -3655)), 3, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0207 : BasePool := (.node gPool6p81_pool81_part_0205
    gPool6p81_pool81_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0208 : BasePool := (.leaf ⟨((8095, -1436,
    -848), (-1660, -6535, -4780), (160, 4852, -6689)), 1, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0209 : BasePool := (.leaf ⟨((-5695, 5704,
    -1828), (-1240, 1345, 8060), (5860, 5828, -71)), 3, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0210 : BasePool := (.node gPool6p81_pool81_part_0208
    gPool6p81_pool81_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0211 : BasePool := (.node gPool6p81_pool81_part_0207
    gPool6p81_pool81_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0212 : BasePool := (.leaf ⟨((-3625, 5288, 5216), (-5800,
    -5641, 1688), (4640, -2920, 6185)), 1, 6, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0213 : BasePool := (.leaf ⟨((-2785, -1760, -7580),
    (-3440,
    -6943, 2876), (-6980, 4124, 1607)), 4, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0214 : BasePool := (.node gPool6p81_pool81_part_0212
    gPool6p81_pool81_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0215 : BasePool := (.leaf ⟨((7965, -1098, 1914), (1590,
    -2115, -7830), (1530, 7914, -1827)), 0, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0216 : BasePool := (.leaf ⟨((-3455, -6440, -3860),
    (-2488,
    4991, -6100), (7084, -1388, -4025)), 1, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0217 : BasePool := (.node gPool6p81_pool81_part_0215
    gPool6p81_pool81_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0218 : BasePool := (.node gPool6p81_pool81_part_0214
    gPool6p81_pool81_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0219 : BasePool := (.node gPool6p81_pool81_part_0211
    gPool6p81_pool81_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0220 : BasePool := (.node gPool6p81_pool81_part_0204
    gPool6p81_pool81_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0221 : BasePool := (.leaf ⟨((-4985, 6100, 2500), (-3020,
    673, -7664), (-5860, -5536, 1823)),
    1, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0222 : BasePool := (.leaf ⟨((-2785, 3440, 6980), (-1760,
    6943, -4124), (-7580, -2876, -1607)), 1,
    6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0223 : BasePool := (.node gPool6p81_pool81_part_0221
    gPool6p81_pool81_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0224 : BasePool := (.leaf ⟨((-6185, -680, -5440), (-5032,
    -2551, 6040), (-2176, 7832, 1495)),
    2, 1, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0225 : BasePool := (.leaf ⟨((-4831, 4460, 5008), (5708,
    -505, 5956), (3520, 6940, -2785)), 2, 3,
    1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0226 : BasePool := (.node gPool6p81_pool81_part_0224
    gPool6p81_pool81_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0227 : BasePool := (.node gPool6p81_pool81_part_0223
    gPool6p81_pool81_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0228 : BasePool := (.leaf ⟨((-3809, -7312, -580), (-2720,
    2015, -7540), (6812, -3284,
    -3335)), 4, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0229 : BasePool := (.leaf ⟨((-1247, 1100, 8096), (6380,
    -4985, 1660), (5104, 6500, -97)),
    4, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0230 : BasePool := (.node gPool6p81_pool81_part_0228
    gPool6p81_pool81_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0231 : BasePool := (.leaf ⟨((-2825, -4504, -6328), (7640,
    -2825, -1400), (-1400, -6328,
    5129)), 4, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0232 : BasePool := (.leaf ⟨((-3335, 3284, 6812), (7540,
    2015, 2720), (-580, 7312, -3809)),
    4, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0233 : BasePool := (.node gPool6p81_pool81_part_0231
    gPool6p81_pool81_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0234 : BasePool := (.node gPool6p81_pool81_part_0230
    gPool6p81_pool81_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0235 : BasePool := (.node gPool6p81_pool81_part_0227
    gPool6p81_pool81_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0236 : BasePool := (.leaf ⟨((1735, -7900, -1700), (8060,
    1567, 944), (-580,
    -1856, 8033)), 3, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0237 : BasePool := (.leaf ⟨((7105, 3944, -1508), (-3640,
    4225, -6100), (-2140,
    5908, 5369)), 3, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0238 : BasePool := (.node gPool6p81_pool81_part_0236
    gPool6p81_pool81_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0239 : BasePool := (.leaf ⟨((1725, -6390, 4950), (2502,
    5235, 5886), (-7686,
    270, 3027)), 0, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0240 : BasePool := (.leaf ⟨((-71, 5860, -5828), (-1828,
    -5695, -5704), (-8060, 1240,
    1345)), 1, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0241 : BasePool := (.node gPool6p81_pool81_part_0239
    gPool6p81_pool81_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0242 : BasePool := (.node gPool6p81_pool81_part_0238
    gPool6p81_pool81_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0243 : BasePool := (.leaf ⟨((7175, 140, 4100), (1516,
    7585,
    -2912), (-3812,
    3280, 6559)), 1, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0244 : BasePool := (.leaf ⟨((4439, -3280, 6152), (-848,
    6985, 4336), (-6920, -2960,
    3415)), 1, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0245 : BasePool := (.node gPool6p81_pool81_part_0243
    gPool6p81_pool81_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0246 : BasePool := (.leaf ⟨((4865, 4340, -5080), (4084,
    -6905, -1988), (-5288,
    -1340, -6209)), 1, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0247 : BasePool := (.leaf ⟨((-7673, 2164, -2180), (2764,
    7423, -2360), (1340,
    -2920, -7615)), 1, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0248 : BasePool := (.node gPool6p81_pool81_part_0246
    gPool6p81_pool81_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0249 : BasePool := (.node gPool6p81_pool81_part_0245
    gPool6p81_pool81_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0250 : BasePool := (.node gPool6p81_pool81_part_0242
    gPool6p81_pool81_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0251 : BasePool := (.node gPool6p81_pool81_part_0235
    gPool6p81_pool81_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0252 : BasePool := (.node gPool6p81_pool81_part_0220
    gPool6p81_pool81_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0253 : BasePool := (.node gPool6p81_pool81_part_0189
    gPool6p81_pool81_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0254 : BasePool := (.node gPool6p81_pool81_part_0126
    gPool6p81_pool81_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0255 : BasePool := (.leaf ⟨((-1607, -4124, -6980), (2876,
    -6943, 3440), (-7580, -1760, 2785)), 1, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0256 : BasePool := (.leaf ⟨((7585, -2960, 1420), (-2080,
    -1567, 7844), (-2540, -7556, -2183)), 1, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0257 : BasePool := (.node gPool6p81_pool81_part_0255
    gPool6p81_pool81_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0258 : BasePool := (.leaf ⟨((-3625, -3928, -6304), (5800,
    -5879, 328), (-4640, -4280, 5335)), 1, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0259 : BasePool := (.leaf ⟨((7105, -4196, 472), (-4060,
    -6535, 3020), (-1160, -2828, -7679)), 1, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0260 : BasePool := (.node gPool6p81_pool81_part_0258
    gPool6p81_pool81_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0261 : BasePool := (.node gPool6p81_pool81_part_0257
    gPool6p81_pool81_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0262 : BasePool := (.leaf ⟨((-2135, 4720, -6440), (-7760,
    343, 2824), (1880, 6776, 4343)), 1, 5,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0263 : BasePool := (.leaf ⟨((-2495, 232, 7876), (-6040,
    5249, -2068), (-5060, -6380, -1415)), 1, 5, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0264 : BasePool := (.node gPool6p81_pool81_part_0262
    gPool6p81_pool81_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0265 : BasePool := (.leaf ⟨((-4663, 5216, -4400), (5984,
    5687, 400), (3280, -2960, -6985)), 2, 1, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0266 : BasePool := (.leaf ⟨((-3193, -6124, 4540), (-4876,
    -2143, -6320), (5860, -5120, -2785)), 2, 1, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0267 : BasePool := (.node gPool6p81_pool81_part_0265
    gPool6p81_pool81_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0268 : BasePool := (.node gPool6p81_pool81_part_0264
    gPool6p81_pool81_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0269 : BasePool := (.node gPool6p81_pool81_part_0261
    gPool6p81_pool81_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0270 : BasePool := (.leaf ⟨((-319, 4508, -6920), (-4060,
    5945, 4060), (7192, 3556,
    1985)), 2, 1, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0271 : BasePool := (.leaf ⟨((-841, -7888, 2320), (7120,
    -1865, -3760), (4112, 1616, 6985)),
    2, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0272 : BasePool := (.node gPool6p81_pool81_part_0270
    gPool6p81_pool81_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0273 : BasePool := (.leaf ⟨((7871, -2500, 328), (-2428,
    -7225, 3196), (-680, -3140,
    -7615)), 2, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0274 : BasePool := (.leaf ⟨((6599, -1540, 4732), (868,
    8095,
    1424), (-4900, -640, 6625)),
    2, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0275 : BasePool := (.node gPool6p81_pool81_part_0273
    gPool6p81_pool81_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0276 : BasePool := (.node gPool6p81_pool81_part_0272
    gPool6p81_pool81_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0277 : BasePool := (.leaf ⟨((-1, -8140, 1432), (-7732,
    -505,
    -2876), (2920, -1340,
    -7615)), 2, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0278 : BasePool := (.leaf ⟨((-3713, 1000, 7316), (6280,
    4735, 2540), (-3884, 6700,
    -2887)), 2, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0279 : BasePool := (.node gPool6p81_pool81_part_0277
    gPool6p81_pool81_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0280 : BasePool := (.leaf ⟨((833, -4540, 6856), (7420,
    3385,
    1340), (-3544, 6020,
    4417)), 2, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0281 : BasePool := (.leaf ⟨((5879, -5272, 2440), (5480,
    6185, 160), (-1928, 1504, 7895)),
    2, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0282 : BasePool := (.node gPool6p81_pool81_part_0280
    gPool6p81_pool81_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0283 : BasePool := (.node gPool6p81_pool81_part_0279
    gPool6p81_pool81_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0284 : BasePool := (.node gPool6p81_pool81_part_0276
    gPool6p81_pool81_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0285 : BasePool := (.node gPool6p81_pool81_part_0269
    gPool6p81_pool81_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0286 : BasePool := (.leaf ⟨((505, -2876, -7732), (1340,
    -7615,
    2920), (-8140, -1432, 1)), 2, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0287 : BasePool := (.leaf ⟨((-185, -4780, -6740), (-8212,
    -641, 680),
    (-916, 6712, -4735)), 3, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0288 : BasePool := (.node gPool6p81_pool81_part_0286
    gPool6p81_pool81_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0289 : BasePool := (.leaf ⟨((4609, -6412, 2440), (-6860,
    -4345,
    1540), (88, -2884, -7745)), 3, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0290 : BasePool := (.leaf ⟨((-4087, -584, 7160), (-3016,
    -7337, -2320),
    (6520, -3760, 3415)), 3, 4, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0291 : BasePool := (.node gPool6p81_pool81_part_0289
    gPool6p81_pool81_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0292 : BasePool := (.node gPool6p81_pool81_part_0288
    gPool6p81_pool81_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0293 : BasePool := (.leaf ⟨((1375, 7988, -1616), (6700,
    -2041, -4388), (-4640, -580, -6815)), 3, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0294 : BasePool := (.leaf ⟨((4831, 5708, -3520), (-4460,
    -505, -6940), (-5008, 5956, 2785)), 4, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0295 : BasePool := (.node gPool6p81_pool81_part_0293
    gPool6p81_pool81_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0296 : BasePool := (.leaf ⟨((-193, -7400, 3676), (7160,
    -1985, -3620), (4124, 3100, 6457)), 4, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0297 : BasePool := (.leaf ⟨((-2615, -3760, -6880), (6224,
    3415,
    -4232), (4768, -6520, 1751)), 4, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0298 : BasePool := (.node gPool6p81_pool81_part_0296
    gPool6p81_pool81_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0299 : BasePool := (.node gPool6p81_pool81_part_0295
    gPool6p81_pool81_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0300 : BasePool := (.node gPool6p81_pool81_part_0292
    gPool6p81_pool81_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0301 : BasePool := (.leaf ⟨((7585, -2080,
    2540), (-2192, -7969, 20), (2444, -692, -7865)), 4, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0302 : BasePool := (.leaf ⟨((-7423, 2764, -2360),
    (-2164, -7673, -2180), (-2920, -1340, 7615)), 4, 4, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0303 : BasePool := (.node gPool6p81_pool81_part_0301
    gPool6p81_pool81_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0304 : BasePool := (.leaf ⟨((1375, 6752,
    -4564), (4400, -4511, -5348), (-6860, -1540, -4345)), 4, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0305 : BasePool := (.leaf ⟨((1735, -4372,
    -6796), (-3380, 5921, -4672), (7340, 3760, -545)), 4, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0306 : BasePool := (.node gPool6p81_pool81_part_0304
    gPool6p81_pool81_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0307 : BasePool := (.node gPool6p81_pool81_part_0303
    gPool6p81_pool81_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0308 : BasePool := (.leaf ⟨((1705, -1288, -7984), (5240,
    6391, 88), (6160, -5080, 2135)), 4, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0309 : BasePool := (.leaf ⟨((-5855, 5824, -332), (-1040,
    -1505, -8060), (-5740, -5668, 1799)), 1, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0310 : BasePool := (.node gPool6p81_pool81_part_0308
    gPool6p81_pool81_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0311 : BasePool := (.leaf ⟨((-3961, -7052, 1700), (-6380,
    2465, -4640), (3452, -3536, -6625)), 3, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0312 : BasePool := (.leaf ⟨((1345, -7192, 3844), (1240,
    4031, 7108), (-8060, -580, 1735)), 3, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0313 : BasePool := (.node gPool6p81_pool81_part_0311
    gPool6p81_pool81_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0314 : BasePool := (.node gPool6p81_pool81_part_0310
    gPool6p81_pool81_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0315 : BasePool := (.node gPool6p81_pool81_part_0307
    gPool6p81_pool81_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0316 : BasePool := (.node gPool6p81_pool81_part_0300
    gPool6p81_pool81_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0317 : BasePool := (.node gPool6p81_pool81_part_0285
    gPool6p81_pool81_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0318 : BasePool := (.leaf ⟨((-2695, 3740, 6860), (5828,
    -3871, 4400), (5204,
    6272, -1375)), 1, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0319 : BasePool := (.leaf ⟨((-3713, 6280, -3884), (-1000,
    -4735, -6700), (-7316,
    -2540, 2887)), 1, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0320 : BasePool := (.node gPool6p81_pool81_part_0318
    gPool6p81_pool81_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0321 : BasePool := (.leaf ⟨((7081, 3760, 2008), (-4208,
    5545, 4456), (680,
    -4840, 6665)), 1, 2, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0322 : BasePool := (.leaf ⟨((-2465, 3520, 7060), (-7888,
    -991, -2260), (-116, -7412,
    3655)), 1, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0323 : BasePool := (.node gPool6p81_pool81_part_0321
    gPool6p81_pool81_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0324 : BasePool := (.node gPool6p81_pool81_part_0320
    gPool6p81_pool81_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0325 : BasePool := (.leaf ⟨((-7609, 212, -3220), (-500,
    -8225, 640),
    (-3188, 784, 7585)), 1, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0326 : BasePool := (.leaf ⟨((-2689, 4652, -6280), (-4820,
    -6215, -2540),
    (-6152, 2836, 4735)), 1, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0327 : BasePool := (.node gPool6p81_pool81_part_0325
    gPool6p81_pool81_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0328 : BasePool := (.leaf ⟨((-1535, 6580, -4760), (-6412,
    1991,
    4820), (4984, 4588, 4735)), 1, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0329 : BasePool := (.leaf ⟨((-6209, -5288, -1340),
    (-5080,
    4865,
    4340), (-1988, 4084, -6905)), 1, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0330 : BasePool := (.node gPool6p81_pool81_part_0328
    gPool6p81_pool81_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0331 : BasePool := (.node gPool6p81_pool81_part_0327
    gPool6p81_pool81_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0332 : BasePool := (.node gPool6p81_pool81_part_0324
    gPool6p81_pool81_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0333 : BasePool := (.leaf ⟨((-3625, 6488,
    -3616), (-5800, 41, 5888), (4640, 5120, 4535)), 1, 5, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0334 : BasePool := (.leaf ⟨((319, 8008, -2020),
    (-8120, -65, -1540), (-1508, 2044, 7865)), 2, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0335 : BasePool := (.node gPool6p81_pool81_part_0333
    gPool6p81_pool81_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0336 : BasePool := (.leaf ⟨((-4127, 764, 7120),
    (6236, 4423, 3140), (-3520, 6940, -2785)), 3, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0337 : BasePool := (.leaf ⟨((-2465, -3520, 7060), (7888,
    -991, 2260), (-116, 7412, 3655)), 3, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0338 : BasePool := (.node gPool6p81_pool81_part_0336
    gPool6p81_pool81_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0339 : BasePool := (.node gPool6p81_pool81_part_0335
    gPool6p81_pool81_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0340 : BasePool := (.leaf ⟨((-4735, 3220, 5960),
    (6548, 4039, 3020), (-1736, 6452, -4865)), 3, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0341 : BasePool := (.leaf ⟨((4537, -1516, -6740),
    (1684, 8063, -680), (6700, -1000, 4735)), 3, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0342 : BasePool := (.node gPool6p81_pool81_part_0340
    gPool6p81_pool81_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0343 : BasePool := (.leaf ⟨((-1697, -6196, -5200),
    (-1196, 5447, -6100), (8000, -500, -2015)), 4, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0344 : BasePool := (.leaf ⟨((673, -1264, -8140), (4736,
    -6623, 1420), (-6740, -4780, 185)), 4, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0345 : BasePool := (.node gPool6p81_pool81_part_0343
    gPool6p81_pool81_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0346 : BasePool := (.node gPool6p81_pool81_part_0342
    gPool6p81_pool81_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0347 : BasePool := (.node gPool6p81_pool81_part_0339
    gPool6p81_pool81_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0348 : BasePool := (.node gPool6p81_pool81_part_0332
    gPool6p81_pool81_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0349 : BasePool := (.leaf ⟨((-4865, -4120, -5260), (1160,
    5887, -5684), (6580, -4084, -2887)), 4, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0350 : BasePool := (.leaf ⟨((4345, 2884, 6412), (1540,
    -7745, 2440), (6860, -88, -4609)), 1, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0351 : BasePool := (.node gPool6p81_pool81_part_0349
    gPool6p81_pool81_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0352 : BasePool := (.leaf ⟨((7585, -2444, -2192), (-2540,
    -7865, -20), (-2080, 692, -7969)), 1, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0353 : BasePool := (.leaf ⟨((3137, 2684, 7160), (-316,
    -7687, 3020), (7640, -1420, -2815)), 1, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0354 : BasePool := (.node gPool6p81_pool81_part_0352
    gPool6p81_pool81_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0355 : BasePool := (.node gPool6p81_pool81_part_0351
    gPool6p81_pool81_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0356 : BasePool := (.leaf ⟨((-1505, 4060, -7040), (4988,
    -5191, -4060), (-6416, -4988, -1505)), 1, 1, 19,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0357 : BasePool := (.leaf ⟨((959, 388, -8200), (4100,
    -7175,
    140), (-7112, -4084, -1025)), 3, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0358 : BasePool := (.node gPool6p81_pool81_part_0356
    gPool6p81_pool81_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0359 : BasePool := (.leaf ⟨((4423, 6236, 3140), (764,
    -4127,
    7120), (6940, -3520, -2785)), 4, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0360 : BasePool := (.leaf ⟨((-3679, -7028, -2320), (5740,
    -4345, 4060), (-4672, 196, 6815)), 3, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0361 : BasePool := (.node gPool6p81_pool81_part_0359
    gPool6p81_pool81_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0362 : BasePool := (.node gPool6p81_pool81_part_0358
    gPool6p81_pool81_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0363 : BasePool := (.node gPool6p81_pool81_part_0355
    gPool6p81_pool81_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0364 : BasePool := (.leaf ⟨((5921, 4628, 3440), (-5300,
    2425, 5860), (2272, -6404, 4705)),
    1, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0365 : BasePool := (.leaf ⟨((-2209, -7888, 1100), (6880,
    -2465, -3860), (4012, -116, 7225)), 1, 4,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0366 : BasePool := (.node gPool6p81_pool81_part_0364
    gPool6p81_pool81_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0367 : BasePool := (.leaf ⟨((-5335, -6280, -640), (-1912,
    809, 8000), (-6016, 5312, -1975)), 1,
    1, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0368 : BasePool := (.leaf ⟨((185, -4780, 6740), (8212,
    -641,
    -680), (916, 6712, 4735)), 1, 4, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0369 : BasePool := (.node gPool6p81_pool81_part_0367
    gPool6p81_pool81_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0370 : BasePool := (.node gPool6p81_pool81_part_0366
    gPool6p81_pool81_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0371 : BasePool := (.leaf ⟨((2233, 7756, 1780), (-4756,
    2783, -6160), (-6380, 640, 5215)),
    1, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0372 : BasePool := (.leaf ⟨((-4295, -6668, -2324),
    (-7060,
    4001, 1568), (-140, 2800, -7775)), 1,
    5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0373 : BasePool := (.node gPool6p81_pool81_part_0371
    gPool6p81_pool81_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0374 : BasePool := (.leaf ⟨((-6905, -140, -4540), (556,
    -8225, -592), (-4508, -800, 6881)), 2,
    2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0375 : BasePool := (.leaf ⟨((4537, 580, 6884), (3620,
    6815,
    -2960), (-5884, 4640, 3487)), 2, 3, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0376 : BasePool := (.node gPool6p81_pool81_part_0374
    gPool6p81_pool81_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0377 : BasePool := (.node gPool6p81_pool81_part_0373
    gPool6p81_pool81_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0378 : BasePool := (.node gPool6p81_pool81_part_0370
    gPool6p81_pool81_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0379 : BasePool := (.node gPool6p81_pool81_part_0363
    gPool6p81_pool81_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0380 : BasePool := (.node gPool6p81_pool81_part_0348
    gPool6p81_pool81_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0381 : BasePool := (.node gPool6p81_pool81_part_0317
    gPool6p81_pool81_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0382 : BasePool := (.leaf ⟨((-127, -7864, -2540), (-8264,
    127, 20), (20, 2540, -7865)), 2, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0383 : BasePool := (.leaf ⟨((7105, 4060, 1160), (3812,
    -5191, -5180),
    (-1816, 4988, -6335)), 2, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0384 : BasePool := (.node gPool6p81_pool81_part_0382
    gPool6p81_pool81_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0385 : BasePool := (.leaf ⟨((71, -1828, -8060), (-5860,
    -5695, 1240),
    (-5828, 5704, -1345)), 2, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0386 : BasePool := (.leaf ⟨((1705, 1288, -7984), (-5240,
    6391, -88), (6160,
    5080, 2135)), 2, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0387 : BasePool := (.node gPool6p81_pool81_part_0385
    gPool6p81_pool81_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0388 : BasePool := (.node gPool6p81_pool81_part_0384
    gPool6p81_pool81_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0389 : BasePool := (.leaf ⟨((-1193, -7624, -2960),
    (-4024,
    -2057,
    6920), (-7120, 2440, -3415)), 3, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0390 : BasePool := (.leaf ⟨((-3233, -3244, 6880), (7244,
    967, 3860),
    (-2320, 7540, 2465)), 3, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0391 : BasePool := (.node gPool6p81_pool81_part_0389
    gPool6p81_pool81_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0392 : BasePool := (.leaf ⟨((4609, -88, -6860), (-2440,
    -7745,
    -1540), (-6412, 2884, -4345)), 3, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0393 : BasePool := (.leaf ⟨((4439, 3280, 6152), (848,
    6985,
    -4336),
    (-6920, 2960, 3415)), 3, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0394 : BasePool := (.node gPool6p81_pool81_part_0392
    gPool6p81_pool81_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0395 : BasePool := (.node gPool6p81_pool81_part_0391
    gPool6p81_pool81_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0396 : BasePool := (.node gPool6p81_pool81_part_0388
    gPool6p81_pool81_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0397 : BasePool := (.leaf ⟨((377, 5260, -6364),
    (-7540, 2815, 1880), (3364, 5720, 4927)), 3, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0398 : BasePool := (.leaf ⟨((-2617, -7820, -556), (-6380,
    2465, -4640), (4556, -1040, -6817)), 3, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0399 : BasePool := (.node gPool6p81_pool81_part_0397
    gPool6p81_pool81_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0400 : BasePool := (.leaf ⟨((2615, -4640, 6320),
    (5536, -3625, -4952), (5552, 5800, 1961)), 3, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0401 : BasePool := (.leaf ⟨((3679, -2320, -7028), (-4672,
    -6815, -196), (-5740, 4060, -4345)), 3, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0402 : BasePool := (.node gPool6p81_pool81_part_0400
    gPool6p81_pool81_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0403 : BasePool := (.node gPool6p81_pool81_part_0399
    gPool6p81_pool81_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0404 : BasePool := (.leaf ⟨((-4865, 4340,
    5080), (-4084, -6905, 1988), (5288, -1340, 6209)), 3, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0405 : BasePool := (.leaf ⟨((7775, 1792, 2156),
    (2800, -5281, -5708), (140, 6100, -5575)), 3, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0406 : BasePool := (.node gPool6p81_pool81_part_0404
    gPool6p81_pool81_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0407 : BasePool := (.leaf ⟨((185, -4004,
    -7228), (8060, -1505, 1040), (-1820, -7072, 3871)), 3, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0408 : BasePool := (.leaf ⟨((5879, 5272, 2440),
    (-5480, 6185, -160), (-1928, -1504, 7895)), 4, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0409 : BasePool := (.node gPool6p81_pool81_part_0407
    gPool6p81_pool81_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0410 : BasePool := (.node gPool6p81_pool81_part_0406
    gPool6p81_pool81_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0411 : BasePool := (.node gPool6p81_pool81_part_0403
    gPool6p81_pool81_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0412 : BasePool := (.node gPool6p81_pool81_part_0396
    gPool6p81_pool81_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0413 : BasePool := (.leaf ⟨((1289, 7048, 4120), (-440,
    -4105, 7160), (8152, -1336, -265)), 4, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0414 : BasePool := (.leaf ⟨((-4663, -5216, -4400),
    (-5984,
    5687, -400), (3280, 2960, -6985)), 4, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0415 : BasePool := (.node gPool6p81_pool81_part_0413
    gPool6p81_pool81_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0416 : BasePool := (.leaf ⟨((-319, -2408, 7900), (8120,
    -1535, -140), (1508, 7756, 2425)), 4, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0417 : BasePool := (.leaf ⟨((-5215, -3860, -5120),
    (-4340,
    6983, -844), (4720, 2156, -6433)), 4, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0418 : BasePool := (.node gPool6p81_pool81_part_0416
    gPool6p81_pool81_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0419 : BasePool := (.node gPool6p81_pool81_part_0415
    gPool6p81_pool81_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0420 : BasePool := (.leaf ⟨((7615, 3140, 680), (-580,
    -377,
    8236), (3160, -7636, -127)), 4, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0421 : BasePool := (.leaf ⟨((2465, 5632, 5524), (2320,
    -6049, 5132), (7540, 20, -3385)), 4, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0422 : BasePool := (.node gPool6p81_pool81_part_0420
    gPool6p81_pool81_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0423 : BasePool := (.leaf ⟨((1015, -5080, 6440), (5800,
    5033, 3056), (-5800, 4144, 4183)), 4, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0424 : BasePool := (.leaf ⟨((-1495, -5440, -6040),
    (-4960,
    -4255, 5060), (-6440, 4540, -2495)), 1, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0425 : BasePool := (.node gPool6p81_pool81_part_0423
    gPool6p81_pool81_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0426 : BasePool := (.node gPool6p81_pool81_part_0422
    gPool6p81_pool81_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0427 : BasePool := (.node gPool6p81_pool81_part_0419
    gPool6p81_pool81_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0428 : BasePool := (.leaf ⟨((-3745, -640, 7340), (-4688,
    6559, -1820), (-5684, -4988, -3335)), 1,
    4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0429 : BasePool := (.leaf ⟨((-185, -7364, 3748), (8260,
    -65,
    280), (-220, 3752, 7361)), 1, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0430 : BasePool := (.node gPool6p81_pool81_part_0428
    gPool6p81_pool81_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0431 : BasePool := (.leaf ⟨((-2975, -2576, 7268), (-7360,
    -1375, -3500), (2300, -7732, -1799)), 2, 6, 2,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0432 : BasePool := (.leaf ⟨((2689, 4652, 6280), (4820,
    -6215, 2540), (6152, 2836, -4735)), 3, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0433 : BasePool := (.node gPool6p81_pool81_part_0431
    gPool6p81_pool81_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0434 : BasePool := (.node gPool6p81_pool81_part_0430
    gPool6p81_pool81_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0435 : BasePool := (.leaf ⟨((6209, -5288, 1340), (5080,
    4865, -4340), (1988, 4084, 6905)), 3, 1,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0436 : BasePool := (.leaf ⟨((3415, -2440, 7120), (-904,
    -7895, -2272), (7472, 160, -3529)), 3, 2, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0437 : BasePool := (.node gPool6p81_pool81_part_0435
    gPool6p81_pool81_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0438 : BasePool := (.leaf ⟨((3713, 6280, 3884), (-1000,
    4735, -6700), (-7316, 2540, 2887)), 3, 2, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0439 : BasePool := (.leaf ⟨((3625, -5800, -4640), (4952,
    -1961, 6320), (-5536, -5552, 2615)), 3, 4, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0440 : BasePool := (.node gPool6p81_pool81_part_0438
    gPool6p81_pool81_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0441 : BasePool := (.node gPool6p81_pool81_part_0437
    gPool6p81_pool81_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0442 : BasePool := (.node gPool6p81_pool81_part_0434
    gPool6p81_pool81_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0443 : BasePool := (.node gPool6p81_pool81_part_0427
    gPool6p81_pool81_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0444 : BasePool := (.node gPool6p81_pool81_part_0412
    gPool6p81_pool81_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0445 : BasePool := (.leaf ⟨((-2681, -2180, 7508), (5308,
    -6335, 56),
    (5740, 4840, 3455)), 2, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0446 : BasePool := (.leaf ⟨((479, -428, -8240), (-1420,
    -8135, 340), (-8128,
    1396, -545)), 4, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0447 : BasePool := (.node gPool6p81_pool81_part_0445
    gPool6p81_pool81_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0448 : BasePool := (.leaf ⟨((4985, 2500, -6100), (-4540,
    6847, -904), (4780,
    3896, 5503)), 3, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0449 : BasePool := (.leaf ⟨((7945, 1160, -1960), (-2104,
    1015, -7928), (-872, 8120,
    1271)), 4, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0450 : BasePool := (.node gPool6p81_pool81_part_0448
    gPool6p81_pool81_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0451 : BasePool := (.node gPool6p81_pool81_part_0447
    gPool6p81_pool81_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0452 : BasePool := (.leaf ⟨((-4705, 388, 6784), (5860,
    4409,
    3812), (-3440,
    6980, -2785)), 4, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0453 : BasePool := (.leaf ⟨((3935, 7120, 1460), (-2720,
    -97,
    7804), (6740, -4196,
    2297)), 3, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0454 : BasePool := (.node gPool6p81_pool81_part_0452
    gPool6p81_pool81_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0455 : BasePool := (.leaf ⟨((-7775, -2800, 140), (-1792,
    5281, 6100), (-2156, 5708,
    -5575)), 4, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0456 : BasePool := (.leaf ⟨((-185, -1420, -8140), (4780,
    6623, -1264), (6740, -4736,
    673)), 4, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0457 : BasePool := (.node gPool6p81_pool81_part_0455
    gPool6p81_pool81_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0458 : BasePool := (.node gPool6p81_pool81_part_0454
    gPool6p81_pool81_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0459 : BasePool := (.node gPool6p81_pool81_part_0451
    gPool6p81_pool81_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0460 : BasePool := (.leaf ⟨((-7389, -90, 3702), (2730,
    -5715, 5310),
    (2502, 5970, 5139)), 0, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0461 : BasePool := (.leaf ⟨((4417, -3644, -5960), (-2044,
    -7417, 3020),
    (-6680, -140, -4865)), 1, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0462 : BasePool := (.node gPool6p81_pool81_part_0460
    gPool6p81_pool81_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0463 : BasePool := (.leaf ⟨((-3935, 7120, -1460), (-7232,
    -4001,
    -20), (-724, 1268, 8135)), 1, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0464 : BasePool := (.leaf ⟨((-319, -7192, -4060), (-4840,
    3455, -5740),
    (6692, 2156, -4345)), 1, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0465 : BasePool := (.node gPool6p81_pool81_part_0463
    gPool6p81_pool81_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0466 : BasePool := (.node gPool6p81_pool81_part_0462
    gPool6p81_pool81_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0467 : BasePool := (.leaf ⟨((-4031, 5800, -4292), (5608,
    -575, -6044), (-4540, -5860, -3655)), 1, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0468 : BasePool := (.leaf ⟨((7735, 2464, 1552), (-1760,
    7465, -3080), (-2320, 2552, 7511)), 1, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0469 : BasePool := (.node gPool6p81_pool81_part_0467
    gPool6p81_pool81_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0470 : BasePool := (.leaf ⟨((-7895, 904, 2272), (2440,
    3415, 7120), (-160, 7472, -3529)), 1, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0471 : BasePool := (.leaf ⟨((5945, 5684, 812), (-140,
    -1025,
    8200), (5740, -5912, -641)), 1, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0472 : BasePool := (.node gPool6p81_pool81_part_0470
    gPool6p81_pool81_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0473 : BasePool := (.node gPool6p81_pool81_part_0469
    gPool6p81_pool81_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0474 : BasePool := (.node gPool6p81_pool81_part_0466
    gPool6p81_pool81_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0475 : BasePool := (.node gPool6p81_pool81_part_0459
    gPool6p81_pool81_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0476 : BasePool := (.leaf ⟨((6185,
    680, -5440), (680, -8233, -256), (-5440, -256, -6217)), 1, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0477 : BasePool := (.leaf ⟨((4543, -4676,
    -5080), (4924, 6457, -1540), (4840, -2180, 6335)), 2, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0478 : BasePool := (.node gPool6p81_pool81_part_0476
    gPool6p81_pool81_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0479 : BasePool := (.leaf ⟨((-4393,
    6776, -1760), (-6776, -3593, 3080), (1760, 3080, 7465)), 2, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0480 : BasePool := (.leaf ⟨((5503, -3896,
    -4780), (-904, -6847, 4540), (-6100, -2500, -4985)), 2, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0481 : BasePool := (.node gPool6p81_pool81_part_0479
    gPool6p81_pool81_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0482 : BasePool := (.node gPool6p81_pool81_part_0478
    gPool6p81_pool81_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0483 : BasePool := (.leaf ⟨((-7337, 400, -3784), (2320,
    6985, -3760), (3016, -4400, -6313)), 2, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0484 : BasePool := (.leaf ⟨((4001, -7060, -1568), (-6668,
    -4295, 2324), (-2800, 140, -7775)), 2, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0485 : BasePool := (.node gPool6p81_pool81_part_0483
    gPool6p81_pool81_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0486 : BasePool := (.leaf ⟨((55, 1408, 8144), (640, 8119,
    -1408), (-8240, 640, -55)), 2, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0487 : BasePool := (.leaf ⟨((-7265, 1180, -3760), (-2300,
    -7673, 2036), (-3200, 2836, 7073)), 2, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0488 : BasePool := (.node gPool6p81_pool81_part_0486
    gPool6p81_pool81_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0489 : BasePool := (.node gPool6p81_pool81_part_0485
    gPool6p81_pool81_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0490 : BasePool := (.node gPool6p81_pool81_part_0482
    gPool6p81_pool81_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0491 : BasePool := (.leaf ⟨((-1535, 8120, -140), (-2408,
    -319, 7900), (7756, 1508, 2425)), 3, 1,
    11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0492 : BasePool := (.leaf ⟨((6337, 3416, 4060), (4984,
    -1663, -6380), (-1820, 7340, -3335)), 3, 1, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0493 : BasePool := (.node gPool6p81_pool81_part_0491
    gPool6p81_pool81_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0494 : BasePool := (.leaf ⟨((7895, 640, 2360), (1856,
    3625,
    -7192), (-1592, 7400, 3319)), 3, 2, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0495 : BasePool := (.leaf ⟨((-5951, -3940, 4168), (5732,
    -4295, 4124), (200, 5860, 5825)), 3, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0496 : BasePool := (.node gPool6p81_pool81_part_0494
    gPool6p81_pool81_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0497 : BasePool := (.node gPool6p81_pool81_part_0493
    gPool6p81_pool81_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0498 : BasePool := (.leaf ⟨((-6313, -2360, 4784), (4280,
    -6665, 2360), (3184, 4280, 6313)), 3, 3,
    12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0499 : BasePool := (.leaf ⟨((-8023, -440, -1936), (-440,
    -7465, 3520), (-1936, 3520, 7223)), 3, 3, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0500 : BasePool := (.node gPool6p81_pool81_part_0498
    gPool6p81_pool81_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0501 : BasePool := (.leaf ⟨((-7417, -3020, -2044), (140,
    -4865, 6680), (-3644, 5960, 4417)), 3, 3,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0502 : BasePool := (.leaf ⟨((-3103, 7420, 1904), (-4060,
    -3335, 6380), (6496, 1460, 4897)), 3, 3, 19,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0503 : BasePool := (.node gPool6p81_pool81_part_0501
    gPool6p81_pool81_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0504 : BasePool := (.node gPool6p81_pool81_part_0500
    gPool6p81_pool81_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0505 : BasePool := (.node gPool6p81_pool81_part_0497
    gPool6p81_pool81_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0506 : BasePool := (.node gPool6p81_pool81_part_0490
    gPool6p81_pool81_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0507 : BasePool := (.node gPool6p81_pool81_part_0475
    gPool6p81_pool81_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0508 : BasePool := (.node gPool6p81_pool81_part_0444
    gPool6p81_pool81_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0509 : BasePool := (.node gPool6p81_pool81_part_0381
    gPool6p81_pool81_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p81_pool81_part_0510 : BasePool := (.node gPool6p81_pool81_part_0254
    gPool6p81_pool81_part_0509)

/-- Generated certificate root. -/
noncomputable def pool81 : BasePool := gPool6p81_pool81_part_0510

theorem pool81_ok : poolValid 19 29 dirs19 dirs29 pool81 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
