/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p47 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool47` for the quad geo pool6p47 case. -/
noncomputable abbrev gPool6p47_pool47_part_0000 : BasePool := (.leaf ⟨((-5215, -4720, 4340), (-2272,
    -3871, -6940), (5996, -5572, 1145)), 1, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0001 : BasePool := (.leaf ⟨((-7127, -4136, 640), (2264,
    -4873, -6280), (3520, -5240, 5335)), 1, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0002 : BasePool := (.node gPool6p47_pool47_part_0000
    gPool6p47_pool47_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0003 : BasePool := (.leaf ⟨((-3199, 3668, 6680),
    (-6100, -5575, 140), (4568, -4876, 4865)), 1, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0004 : BasePool := (.leaf ⟨((-3193, 2876, -7060),
    (1124, -7393, -3520), (-7540, -2320, 2465)), 1, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0005 : BasePool := (.node gPool6p47_pool47_part_0003
    gPool6p47_pool47_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0006 : BasePool := (.node gPool6p47_pool47_part_0002
    gPool6p47_pool47_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0007 : BasePool := (.leaf ⟨((7745,
    -2440, -1540), (-88, -4609, 6860), (-2884, -6412, -4345)), 1, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0008 : BasePool := (.leaf ⟨((4031,
    -5380, 4808), (-4292, -6215, -3356), (5800, -860, -5825)), 1, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0009 : BasePool := (.node gPool6p47_pool47_part_0007
    gPool6p47_pool47_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0010 : BasePool := (.leaf ⟨((-3335, 4060, -6380), (-676,
    -7105, -4168), (-7532, -1160, 3199)), 1, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0011 : BasePool := (.leaf ⟨((3233, -2320, 7244), (-6880,
    2465, 3860), (-3244, -7540, -967)), 1, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0012 : BasePool := (.node gPool6p47_pool47_part_0010
    gPool6p47_pool47_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0013 : BasePool := (.node gPool6p47_pool47_part_0009
    gPool6p47_pool47_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0014 : BasePool := (.node gPool6p47_pool47_part_0006
    gPool6p47_pool47_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0015 : BasePool := (.leaf ⟨((-5369, 1540, -6092), (-892,
    7745, 2744), (6220, 2440, -4865)), 1, 2,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0016 : BasePool := (.leaf ⟨((3905, 1340, 7160), (-1156,
    8135, -892), (-7192, -580, 4031)), 1, 3, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0017 : BasePool := (.node gPool6p47_pool47_part_0015
    gPool6p47_pool47_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0018 : BasePool := (.leaf ⟨((575, 860, -8200), (8156,
    1145,
    692), (1208, -8140, -769)), 1, 3, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0019 : BasePool := (.leaf ⟨((-3881, 3520, -6392), (-1408,
    -7465, -3256), (-7160, -440, 4105)), 1, 3, 7,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0020 : BasePool := (.node gPool6p47_pool47_part_0018
    gPool6p47_pool47_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0021 : BasePool := (.node gPool6p47_pool47_part_0017
    gPool6p47_pool47_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0022 : BasePool := (.leaf ⟨((-1289, -440, 8152), (-7048,
    -4105, -1336), (4120, -7160, 265)),
    1, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0023 : BasePool := (.leaf ⟨((5975, -3640, 4400), (2744,
    7415, 2408), (-5008, -280, 6569)), 1, 3,
    10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0024 : BasePool := (.node gPool6p47_pool47_part_0022
    gPool6p47_pool47_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0025 : BasePool := (.leaf ⟨((-1705, 7160, -3760), (1784,
    -3415, -7312), (-7888, -2320, -841)),
    1, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0026 : BasePool := (.leaf ⟨((-1025, -140, 8200), (4084,
    -7175, 388), (7112, 4100, 959)), 1, 3, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0027 : BasePool := (.node gPool6p47_pool47_part_0025
    gPool6p47_pool47_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0028 : BasePool := (.node gPool6p47_pool47_part_0024
    gPool6p47_pool47_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0029 : BasePool := (.node gPool6p47_pool47_part_0021
    gPool6p47_pool47_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0030 : BasePool := (.node gPool6p47_pool47_part_0014
    gPool6p47_pool47_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0031 : BasePool := (.leaf ⟨((-1751, 6880, -4232), (4768,
    -2615, -6224),
    (-6520, -3760, -3415)), 1, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0032 : BasePool := (.leaf ⟨((-671, -1340, 8128), (8228,
    -505, 596), (400,
    8140, 1375)), 1, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0033 : BasePool := (.node gPool6p47_pool47_part_0031
    gPool6p47_pool47_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0034 : BasePool := (.leaf ⟨((377, 3140, -7636), (-580,
    -7615, -3160),
    (-8236, 680, -127)), 1, 3, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0035 : BasePool := (.leaf ⟨((-3071, -4340, 6328), (7028,
    1145, 4196), (-3080,
    6940, 3265)), 1, 3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0036 : BasePool := (.node gPool6p47_pool47_part_0034
    gPool6p47_pool47_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0037 : BasePool := (.node gPool6p47_pool47_part_0033
    gPool6p47_pool47_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0038 : BasePool := (.leaf ⟨((-7585, -1420, 2960), (-2708,
    6919,
    -3620), (-1856, -4292, -6815)), 1, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0039 : BasePool := (.leaf ⟨((-2695, -1540, -7660),
    (-7108,
    -2881,
    3080), (-3244, 7592, -385)), 1, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0040 : BasePool := (.node gPool6p47_pool47_part_0038
    gPool6p47_pool47_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0041 : BasePool := (.leaf ⟨((6313, 3016, -4400), (3784,
    -7337,
    400), (-3760, -2320, -6985)), 1, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0042 : BasePool := (.leaf ⟨((-7489, -3448, -580), (1880,
    -2815,
    -7540), (2948, -6964, 3335)), 1, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0043 : BasePool := (.node gPool6p47_pool47_part_0041
    gPool6p47_pool47_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0044 : BasePool := (.node gPool6p47_pool47_part_0040
    gPool6p47_pool47_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0045 : BasePool := (.node gPool6p47_pool47_part_0037
    gPool6p47_pool47_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0046 : BasePool := (.leaf ⟨((-4927, -3364,
    5720), (-6364, 377, -5260), (1880, -7540, -2815)), 1, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0047 : BasePool := (.leaf ⟨((-1567, 1856,
    -7900), (-944, -8033, -1700), (-8060, 580, 1735)), 1, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0048 : BasePool := (.node gPool6p47_pool47_part_0046
    gPool6p47_pool47_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0049 : BasePool := (.leaf ⟨((7879, 1828,
    -1700), (580, -6815, -4640), (-2428, 4304, -6625)), 1, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0050 : BasePool := (.leaf ⟨((-1025, 1000,
    8140), (5032, -6401, 1420), (6476, 5132, 185)), 1, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0051 : BasePool := (.node gPool6p47_pool47_part_0049
    gPool6p47_pool47_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0052 : BasePool := (.node gPool6p47_pool47_part_0048
    gPool6p47_pool47_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0053 : BasePool := (.leaf ⟨((-287,
    16, 8260), (-6016, 5663, -220), (-5660, -6020, -185)), 1, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0054 : BasePool := (.leaf ⟨((2465, 1040,
    7820), (-4640, 6817, 556), (-6380, -4556, 2617)), 1, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0055 : BasePool := (.node gPool6p47_pool47_part_0053
    gPool6p47_pool47_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0056 : BasePool := (.leaf ⟨((-2015, -500,
    -8000), (6100, -5447, -1196), (-5200, -6196, 1697)), 1, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0057 : BasePool := (.leaf ⟨((5575, -2156,
    -5708), (-140, -7775, 2800), (-6100, -1792, -5281)), 1, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0058 : BasePool := (.node gPool6p47_pool47_part_0056
    gPool6p47_pool47_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0059 : BasePool := (.node gPool6p47_pool47_part_0055
    gPool6p47_pool47_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0060 : BasePool := (.node gPool6p47_pool47_part_0052
    gPool6p47_pool47_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0061 : BasePool := (.node gPool6p47_pool47_part_0045
    gPool6p47_pool47_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0062 : BasePool := (.node gPool6p47_pool47_part_0030
    gPool6p47_pool47_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0063 : BasePool := (.leaf ⟨((1975, 4288, 6784), (-8000,
    1609, 1312), (-640, -6880, 4535)), 1, 5, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0064 : BasePool := (.leaf ⟨((5855, 332, -5824), (-5740,
    1799, -5668), (1040, 8060, 1505)), 1, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0065 : BasePool := (.node gPool6p47_pool47_part_0063
    gPool6p47_pool47_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0066 : BasePool := (.leaf ⟨((-5975, -2744, 5008), (-3640,
    7415, -280), (-4400, -2408, -6569)), 1, 5, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0067 : BasePool := (.leaf ⟨((6905, 4508, -556), (-4540,
    6881, -592), (140, 800, 8225)), 1, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0068 : BasePool := (.node gPool6p47_pool47_part_0066
    gPool6p47_pool47_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0069 : BasePool := (.node gPool6p47_pool47_part_0065
    gPool6p47_pool47_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0070 : BasePool := (.leaf ⟨((6335, 2564, -4648), (-3140,
    -4025, -6500), (-4280, 6748, -2111)), 1,
    5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0071 : BasePool := (.leaf ⟨((-8135, 340, 1420), (20,
    8063,
    -1816), (-1460, -1784, -7937)), 1, 5, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0072 : BasePool := (.node gPool6p47_pool47_part_0070
    gPool6p47_pool47_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0073 : BasePool := (.leaf ⟨((3935, -592, 7244), (2720,
    -7519, -2092), (6740, 3380, -3385)), 1, 5,
    14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0074 : BasePool := (.leaf ⟨((65, 6776, -4732), (3640,
    4225,
    6100), (7420, -2132, -2951)), 1, 5, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0075 : BasePool := (.node gPool6p47_pool47_part_0073
    gPool6p47_pool47_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0076 : BasePool := (.node gPool6p47_pool47_part_0072
    gPool6p47_pool47_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0077 : BasePool := (.node gPool6p47_pool47_part_0069
    gPool6p47_pool47_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0078 : BasePool := (.leaf ⟨((2335, -5648, -5564), (-6880,
    1439, -4348), (3940, 5860,
    -4295)), 1, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0079 : BasePool := (.leaf ⟨((-3335, -6380, 4060), (7340,
    -1663, 3416), (-1820, 4984,
    6337)), 1, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0080 : BasePool := (.node gPool6p47_pool47_part_0078
    gPool6p47_pool47_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0081 : BasePool := (.leaf ⟨((-1985, 3556, 7192), (-4060,
    5945, -4060), (-6920,
    -4508, 319)), 1, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0082 : BasePool := (.leaf ⟨((-8095, 1232, 1124), (640,
    -2849, 7732), (1540, 7660,
    2695)), 1, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0083 : BasePool := (.node gPool6p47_pool47_part_0081
    gPool6p47_pool47_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0084 : BasePool := (.node gPool6p47_pool47_part_0080
    gPool6p47_pool47_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0085 : BasePool := (.leaf ⟨((-4673, 2236, 6440), (-5764,
    2873, -5180),
    (-3640, -7420, -65)), 2, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0086 : BasePool := (.leaf ⟨((-2311, -748, 7900), (-6700,
    -4225, -2360),
    (4252, -7064, 575)), 2, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0087 : BasePool := (.node gPool6p47_pool47_part_0085
    gPool6p47_pool47_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0088 : BasePool := (.leaf ⟨((-2615, 6880, -3760), (4768,
    -1751,
    -6520), (-6224, -4232, -3415)), 2, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0089 : BasePool := (.leaf ⟨((-967, 7244, -3860), (3244,
    -3233,
    -6880), (-7540, -2320, -2465)), 2, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0090 : BasePool := (.node gPool6p47_pool47_part_0088
    gPool6p47_pool47_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0091 : BasePool := (.node gPool6p47_pool47_part_0087
    gPool6p47_pool47_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0092 : BasePool := (.node gPool6p47_pool47_part_0084
    gPool6p47_pool47_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0093 : BasePool := (.node gPool6p47_pool47_part_0077
    gPool6p47_pool47_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0094 : BasePool := (.leaf ⟨((-5569, 4508, 4120), (-1180,
    -6265, 5260), (5992, 2956, 4865)), 2, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0095 : BasePool := (.leaf ⟨((-553, 7640, -3104), (-5080,
    2135, 6160), (6496, 2320, 4553)), 2, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0096 : BasePool := (.node gPool6p47_pool47_part_0094
    gPool6p47_pool47_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0097 : BasePool := (.leaf ⟨((-127, 2540, 7864), (-20,
    -7865,
    2540), (8264, 20, 127)), 2, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0098 : BasePool := (.leaf ⟨((5975,
    -3640, -4400), (2744, 7415, -2408), (5008, 280, 6569)), 2, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0099 : BasePool := (.node gPool6p47_pool47_part_0097
    gPool6p47_pool47_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0100 : BasePool := (.node gPool6p47_pool47_part_0096
    gPool6p47_pool47_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0101 : BasePool := (.leaf ⟨((-6905, -860, 4460), (3676,
    -5825, 4568), (2668, 5800, 5249)), 2, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0102 : BasePool := (.leaf ⟨((-3487, 4640, 5884), (-2960,
    -6815, 3620), (6884, -580, 4537)), 2, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0103 : BasePool := (.node gPool6p47_pool47_part_0101
    gPool6p47_pool47_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0104 : BasePool := (.leaf ⟨((-2551, -6040, 5032), (-7832,
    1495, -2176), (680, -5440, -6185)), 2, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0105 : BasePool := (.leaf ⟨((-2687, 4780, -6184), (-20,
    6535, 5060), (7816, 1660, -2113)), 2, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0106 : BasePool := (.node gPool6p47_pool47_part_0104
    gPool6p47_pool47_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0107 : BasePool := (.node gPool6p47_pool47_part_0103
    gPool6p47_pool47_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0108 : BasePool := (.node gPool6p47_pool47_part_0100
    gPool6p47_pool47_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0109 : BasePool := (.leaf ⟨((4345, 5740, -4060), (-2156,
    -3455, -7192), (-6692, 4840, -319)), 2, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0110 : BasePool := (.leaf ⟨((-2825, -7640, 1400), (7336,
    -2135, 3152), (-2552, 2320, 7511)), 2, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0111 : BasePool := (.node gPool6p47_pool47_part_0109
    gPool6p47_pool47_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0112 : BasePool := (.leaf ⟨((-3193, -4540, 6124), (5860,
    2785, 5120), (-4876, 6320, 2143)), 2, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0113 : BasePool := (.leaf ⟨((-4103, -2300, -6796), (3940,
    -7265, 80), (-5996, -3200, 4703)), 2, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0114 : BasePool := (.node gPool6p47_pool47_part_0112
    gPool6p47_pool47_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0115 : BasePool := (.node gPool6p47_pool47_part_0111
    gPool6p47_pool47_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0116 : BasePool := (.leaf ⟨((1081, -2780, -7708), (4292,
    6815, -1856), (6980, -3760, 2335)), 2, 3,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0117 : BasePool := (.leaf ⟨((-5417, -5960, 1856), (-4280,
    5335, 4640), (-4544, 2080, -6583)), 2, 3, 11,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0118 : BasePool := (.node gPool6p47_pool47_part_0116
    gPool6p47_pool47_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0119 : BasePool := (.leaf ⟨((575, 2360, 7900), (7064,
    -4225,
    748), (4252, 6700, -2311)), 2, 3, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0120 : BasePool := (.leaf ⟨((7295, 440, -3860), (3704,
    -3265, 6628), (-1172, -7580, -3079)), 2, 3, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0121 : BasePool := (.node gPool6p47_pool47_part_0119
    gPool6p47_pool47_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0122 : BasePool := (.node gPool6p47_pool47_part_0118
    gPool6p47_pool47_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0123 : BasePool := (.node gPool6p47_pool47_part_0115
    gPool6p47_pool47_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0124 : BasePool := (.node gPool6p47_pool47_part_0108
    gPool6p47_pool47_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0125 : BasePool := (.node gPool6p47_pool47_part_0093
    gPool6p47_pool47_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0126 : BasePool := (.node gPool6p47_pool47_part_0062
    gPool6p47_pool47_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0127 : BasePool := (.leaf ⟨((-5033, 1960, -6256), (3160,
    -6185, -4480), (-5744, -5120, 3017)), 2, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0128 : BasePool := (.leaf ⟨((967, -3860, 7244), (7540,
    -2465,
    -2320), (3244, 6880, 3233)), 2, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0129 : BasePool := (.node gPool6p47_pool47_part_0127
    gPool6p47_pool47_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0130 : BasePool := (.leaf ⟨((4609, -5720, 3788), (6712,
    2815,
    -3916), (1420, 5260, 6215)), 2, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0131 : BasePool := (.leaf ⟨((-7615, 1340, 2920), (-2876,
    505, -7732),
    (-1432, -8140, 1)), 2, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0132 : BasePool := (.node gPool6p47_pool47_part_0130
    gPool6p47_pool47_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0133 : BasePool := (.node gPool6p47_pool47_part_0129
    gPool6p47_pool47_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0134 : BasePool := (.leaf ⟨((991, 3520, 7412), (7888,
    -2465,
    116), (2260, 7060, -3655)), 2, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0135 : BasePool := (.leaf ⟨((2297, 1460, 7804), (-6740,
    -3935, 2720),
    (4196, -7120, 97)), 2, 3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0136 : BasePool := (.node gPool6p47_pool47_part_0134
    gPool6p47_pool47_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0137 : BasePool := (.leaf ⟨((-6143, -4376, 3380), (1576,
    3457, 7340),
    (-5300, 6100, -1735)), 2, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0138 : BasePool := (.leaf ⟨((3905, 7160, -1340), (-7192,
    4031, 580), (1156,
    892, 8135)), 2, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0139 : BasePool := (.node gPool6p47_pool47_part_0137
    gPool6p47_pool47_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0140 : BasePool := (.node gPool6p47_pool47_part_0136
    gPool6p47_pool47_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0141 : BasePool := (.node gPool6p47_pool47_part_0133
    gPool6p47_pool47_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0142 : BasePool := (.leaf ⟨((-7511, -3152, 1400), (2320,
    -2135, 7640), (-2552, 7336, 2825)), 2, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0143 : BasePool := (.leaf ⟨((199, 2668, 7820), (7820,
    2465,
    -1040), (-2668, 7424, -2465)), 2, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0144 : BasePool := (.node gPool6p47_pool47_part_0142
    gPool6p47_pool47_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0145 : BasePool := (.leaf ⟨((5249, -232, -6380), (-6040,
    2495, -5060), (2068, 7876, 1415)), 2, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0146 : BasePool := (.leaf ⟨((2047, -2696, -7540), (-5704,
    -5953, 580), (-5620, 5060, -3335)), 2, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0147 : BasePool := (.node gPool6p47_pool47_part_0145
    gPool6p47_pool47_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0148 : BasePool := (.node gPool6p47_pool47_part_0144
    gPool6p47_pool47_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0149 : BasePool := (.leaf ⟨((-2759, 412,
    -7780), (-1660, -8095, 160), (-7612, 1616, 2785)), 2, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0150 : BasePool := (.leaf ⟨((-3839, 4852,
    5480), (5300, -2425, 5860), (5048, 6236, -1985)), 2, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0151 : BasePool := (.node gPool6p47_pool47_part_0149
    gPool6p47_pool47_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0152 : BasePool := (.leaf ⟨((-7615, -580,
    3160), (-1532, 7801, -2260), (-2824, -2668, -7295)), 2, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0153 : BasePool := (.leaf ⟨((-641, -5912,
    -5740), (-8200, 1025, -140), (812, 5684, -5945)), 2, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0154 : BasePool := (.node gPool6p47_pool47_part_0152
    gPool6p47_pool47_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0155 : BasePool := (.node gPool6p47_pool47_part_0151
    gPool6p47_pool47_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0156 : BasePool := (.node gPool6p47_pool47_part_0148
    gPool6p47_pool47_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0157 : BasePool := (.node gPool6p47_pool47_part_0141
    gPool6p47_pool47_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0158 : BasePool := (.leaf ⟨((-2825, -2552, -7336), (1400,
    7511, -3152), (7640, -2320, -2135)), 2, 5, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0159 : BasePool := (.leaf ⟨((3385, -1340, -7420), (-6020,
    4417, -3544), (4540, 6856, 833)), 2, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0160 : BasePool := (.node gPool6p47_pool47_part_0158
    gPool6p47_pool47_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0161 : BasePool := (.leaf ⟨((1705, 7984, -1288), (-6160,
    2135, 5080), (5240, -88, 6391)), 2, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0162 : BasePool := (.leaf ⟨((7225, 2428, -3196), (2500,
    -7871, -328), (-3140, -680, -7615)), 2, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0163 : BasePool := (.node gPool6p47_pool47_part_0161
    gPool6p47_pool47_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0164 : BasePool := (.node gPool6p47_pool47_part_0160
    gPool6p47_pool47_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0165 : BasePool := (.leaf ⟨((-2345, -6968, 3776), (3640,
    2551, 6968), (-7040, 3640, 2345)), 2, 5,
    11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0166 : BasePool := (.leaf ⟨((-3335, 4780, -5860), (-7540,
    -2593, 2176), (-580, 6224, 5407)), 2, 5, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0167 : BasePool := (.node gPool6p47_pool47_part_0165
    gPool6p47_pool47_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0168 : BasePool := (.leaf ⟨((4105, -3944, -5992), (-6440,
    1015, -5080), (3160, 7192, -2569)), 2, 5,
    14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0169 : BasePool := (.leaf ⟨((3745, 6256, -3892), (7360,
    -2975, 2300), (340, -4508, -6919)), 2, 5, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0170 : BasePool := (.node gPool6p47_pool47_part_0168
    gPool6p47_pool47_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0171 : BasePool := (.node gPool6p47_pool47_part_0167
    gPool6p47_pool47_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0172 : BasePool := (.node gPool6p47_pool47_part_0164
    gPool6p47_pool47_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0173 : BasePool := (.leaf ⟨((-7105, -4168, 676), (-1160,
    3199, 7532), (-4060, 6380,
    -3335)), 2, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0174 : BasePool := (.leaf ⟨((3415, 2320, 7160), (3760,
    -7337, 584), (6520, 3016, -4087)),
    2, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0175 : BasePool := (.node gPool6p47_pool47_part_0173
    gPool6p47_pool47_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0176 : BasePool := (.leaf ⟨((-3655, 6044, -4292), (5860,
    -575, -5800), (-4540, -5608,
    -4031)), 2, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0177 : BasePool := (.leaf ⟨((1985, -4060, -6920), (-7900,
    -2233, -956), (-1400, 6844,
    -4417)), 2, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0178 : BasePool := (.node gPool6p47_pool47_part_0176
    gPool6p47_pool47_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0179 : BasePool := (.node gPool6p47_pool47_part_0175
    gPool6p47_pool47_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0180 : BasePool := (.leaf ⟨((5575, -3668, -4876), (-6100,
    -3199, -4568),
    (140, 6680, -4865)), 2, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0181 : BasePool := (.leaf ⟨((3385, -5132, -5524), (-20,
    6049, -5632), (7540,
    2320, 2465)), 2, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0182 : BasePool := (.node gPool6p47_pool47_part_0180
    gPool6p47_pool47_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0183 : BasePool := (.leaf ⟨((2465, -7540, 2320), (3860,
    -967, -7244), (6880,
    3244, 3233)), 2, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0184 : BasePool := (.leaf ⟨((-5129, 728, -6440), (6440,
    1495, -4960), (728, -8096,
    -1495)), 3, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0185 : BasePool := (.node gPool6p47_pool47_part_0183
    gPool6p47_pool47_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0186 : BasePool := (.node gPool6p47_pool47_part_0182
    gPool6p47_pool47_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0187 : BasePool := (.node gPool6p47_pool47_part_0179
    gPool6p47_pool47_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0188 : BasePool := (.node gPool6p47_pool47_part_0172
    gPool6p47_pool47_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0189 : BasePool := (.node gPool6p47_pool47_part_0157
    gPool6p47_pool47_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0190 : BasePool := (.leaf ⟨((1345, -1240, -8060),
    (7192, 4031, 580), (3844, -7108, 1735)), 3, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0191 : BasePool := (.leaf ⟨((-1505, 8060, -1040), (-5668,
    -1799, -5740), (-5824, -332, 5855)), 3, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0192 : BasePool := (.node gPool6p47_pool47_part_0190
    gPool6p47_pool47_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0193 : BasePool := (.leaf ⟨((7039, 2552, -3500),
    (3640, -7105, 2140), (-2348, -3364, -7175)), 3, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0194 : BasePool := (.leaf ⟨((-3655, 5860, -4540),
    (2428, 5729, 5440), (7004, 1072, -4255)), 3, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0195 : BasePool := (.node gPool6p47_pool47_part_0193
    gPool6p47_pool47_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0196 : BasePool := (.node gPool6p47_pool47_part_0192
    gPool6p47_pool47_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0197 : BasePool := (.leaf ⟨((-1735,
    -7340, 3380), (-6796, -545, -4672), (4372, -3760, -5921)), 3, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0198 : BasePool := (.leaf ⟨((2815, 7160,
    -3020), (776, -3455, -7468), (-7732, 2260, -1849)), 3, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0199 : BasePool := (.node gPool6p47_pool47_part_0197
    gPool6p47_pool47_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0200 : BasePool := (.leaf ⟨((1849,
    3020, 7468), (7732, -2815, -776), (2260, 7160, -3455)), 3, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0201 : BasePool := (.leaf ⟨((-3913, -7280,
    -16), (3440, -1865, 7280), (-6416, 3440, 3913)), 3, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0202 : BasePool := (.node gPool6p47_pool47_part_0200
    gPool6p47_pool47_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0203 : BasePool := (.node gPool6p47_pool47_part_0199
    gPool6p47_pool47_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0204 : BasePool := (.node gPool6p47_pool47_part_0196
    gPool6p47_pool47_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0205 : BasePool := (.leaf ⟨((1799, -2300, -7732), (-7268,
    2975, -2576), (3500, 7360, -1375)), 3, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0206 : BasePool := (.leaf ⟨((6265, -340, 5380), (-4916,
    -3745, 5488), (2212, -7360, -3041)), 3, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0207 : BasePool := (.node gPool6p47_pool47_part_0205
    gPool6p47_pool47_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0208 : BasePool := (.leaf ⟨((-2311, -7580, 2348), (-1348,
    2785, 7664), (-7820, 1760, -2015)), 3, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0209 : BasePool := (.leaf ⟨((4417, -4456, 5380), (-5656,
    -6017, -340), (4100, -3500, -6265)), 3, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0210 : BasePool := (.node gPool6p47_pool47_part_0208
    gPool6p47_pool47_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0211 : BasePool := (.node gPool6p47_pool47_part_0207
    gPool6p47_pool47_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0212 : BasePool := (.leaf ⟨((-5249, 4232, 4780), (-5800,
    -575, -5860), (-2668, -7076, 3335)), 3, 4,
    1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0213 : BasePool := (.leaf ⟨((-3871, 3328, 6500), (7280,
    2335, 3140), (-572, 7196, -4025)), 3, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0214 : BasePool := (.node gPool6p47_pool47_part_0212
    gPool6p47_pool47_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0215 : BasePool := (.leaf ⟨((-6583, -1856, 4640), (-4544,
    5417, -4280), (-2080, -5960, -5335)), 3, 4, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0216 : BasePool := (.leaf ⟨((1735, -580, -8060), (-7108,
    -4031, -1240), (-3844, 7192, -1345)), 3, 4, 19,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0217 : BasePool := (.node gPool6p47_pool47_part_0215
    gPool6p47_pool47_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0218 : BasePool := (.node gPool6p47_pool47_part_0214
    gPool6p47_pool47_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0219 : BasePool := (.node gPool6p47_pool47_part_0211
    gPool6p47_pool47_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0220 : BasePool := (.node gPool6p47_pool47_part_0204
    gPool6p47_pool47_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0221 : BasePool := (.leaf ⟨((385, -3244, -7592), (-7660,
    2695, -1540), (3080,
    7108, -2881)), 3, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0222 : BasePool := (.leaf ⟨((-3335, 2948, 6964), (-580,
    7489, -3448), (-7540, -1880,
    -2815)), 3, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0223 : BasePool := (.node gPool6p47_pool47_part_0221
    gPool6p47_pool47_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0224 : BasePool := (.leaf ⟨((4295, -5732, 4124), (3940,
    5951, 4168), (-5860, -200,
    5825)), 3, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0225 : BasePool := (.leaf ⟨((2335, 1856, 7708), (3760,
    6815,
    -2780), (-6980, 4292, 1081)),
    3, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0226 : BasePool := (.node gPool6p47_pool47_part_0224
    gPool6p47_pool47_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0227 : BasePool := (.node gPool6p47_pool47_part_0223
    gPool6p47_pool47_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0228 : BasePool := (.leaf ⟨((-1495, 8128, 104), (-5440,
    -1079, 6128), (6040, 1040,
    5545)), 3, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0229 : BasePool := (.leaf ⟨((4985, 6100, -2500), (-3020,
    -673, -7664), (-5860, 5536,
    1823)), 3, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0230 : BasePool := (.node gPool6p47_pool47_part_0228
    gPool6p47_pool47_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0231 : BasePool := (.leaf ⟨((-2495, -424, -7868), (-6440,
    4865, 1780), (4540,
    6668, -1799)), 3, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0232 : BasePool := (.leaf ⟨((-185, -220, 8260), (6020,
    -5663, -16), (5660, 6016,
    287)), 3, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0233 : BasePool := (.node gPool6p47_pool47_part_0231
    gPool6p47_pool47_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0234 : BasePool := (.node gPool6p47_pool47_part_0230
    gPool6p47_pool47_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0235 : BasePool := (.node gPool6p47_pool47_part_0227
    gPool6p47_pool47_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0236 : BasePool := (.leaf ⟨((5695, -1828, 5704), (-5860,
    -71, 5828),
    (-1240, -8060, -1345)), 3, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0237 : BasePool := (.leaf ⟨((-2335, -5648, 5564), (6880,
    1439, 4348),
    (-3940, 5860, 4295)), 3, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0238 : BasePool := (.node gPool6p47_pool47_part_0236
    gPool6p47_pool47_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0239 : BasePool := (.leaf ⟨((-1415, 5060, -6380), (-220,
    -6497,
    -5104), (-8140, -704, 1247)), 3, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0240 : BasePool := (.leaf ⟨((-2785, 3520, 6940), (-5008,
    4831,
    -4460), (-5956, -5708, 505)), 4, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0241 : BasePool := (.node gPool6p47_pool47_part_0239
    gPool6p47_pool47_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0242 : BasePool := (.node gPool6p47_pool47_part_0238
    gPool6p47_pool47_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0243 : BasePool := (.leaf ⟨((3463, 5684, -4900),
    (5684, 1537, 5800), (4900, -5800, -3265)), 4, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0244 : BasePool := (.leaf ⟨((5641, 1688, -5800), (-2920,
    -6185, -4640), (-5288, 5216, -3625)), 4, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0245 : BasePool := (.node gPool6p47_pool47_part_0243
    gPool6p47_pool47_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0246 : BasePool := (.leaf ⟨((-641, -8200, 812),
    (5912, -1025, -5684), (5740, 140, 5945)), 4, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0247 : BasePool := (.leaf ⟨((-4417, -6020, 3544), (-1340,
    -3385, -7420), (6856, -4540, 833)), 4, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0248 : BasePool := (.node gPool6p47_pool47_part_0246
    gPool6p47_pool47_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0249 : BasePool := (.node gPool6p47_pool47_part_0245
    gPool6p47_pool47_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0250 : BasePool := (.node gPool6p47_pool47_part_0242
    gPool6p47_pool47_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0251 : BasePool := (.node gPool6p47_pool47_part_0235
    gPool6p47_pool47_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0252 : BasePool := (.node gPool6p47_pool47_part_0220
    gPool6p47_pool47_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0253 : BasePool := (.node gPool6p47_pool47_part_0189
    gPool6p47_pool47_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0254 : BasePool := (.node gPool6p47_pool47_part_0126
    gPool6p47_pool47_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0255 : BasePool := (.leaf ⟨((6185, 1960, -5120), (3416,
    -7415, 1288), (-4288, -3080, -6359)), 4, 2,
    5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0256 : BasePool := (.leaf ⟨((3745, 7340, -640), (-5684,
    3335, 4988), (4688, -1820, 6559)), 4, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0257 : BasePool := (.node gPool6p47_pool47_part_0255
    gPool6p47_pool47_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0258 : BasePool := (.leaf ⟨((-3935, -5440, 4820), (-7024,
    4255, -932), (-1868, -4540, -6649)), 4, 2, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0259 : BasePool := (.leaf ⟨((4865, -1460, 6520), (-5684,
    3335, 4988), (-3512, -7420, 959)), 4, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0260 : BasePool := (.node gPool6p47_pool47_part_0258
    gPool6p47_pool47_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0261 : BasePool := (.node gPool6p47_pool47_part_0257
    gPool6p47_pool47_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0262 : BasePool := (.leaf ⟨((5953, 4760, -3196), (-4760,
    1535, -6580), (-3196, 6580, 3847)), 4, 2,
    14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0263 : BasePool := (.leaf ⟨((-1865, -3760, -7120), (1616,
    6985, -4112), (7888, -2320, -841)), 4, 2, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0264 : BasePool := (.node gPool6p47_pool47_part_0262
    gPool6p47_pool47_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0265 : BasePool := (.leaf ⟨((5855, 3760, -4460), (5216,
    -545, 6388), (2612, -7340, -2759)), 4, 2, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0266 : BasePool := (.leaf ⟨((1351, -1180, -8068), (-7868,
    -2335, -976), (-2140, 7840, -1505)), 4, 3, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0267 : BasePool := (.node gPool6p47_pool47_part_0265
    gPool6p47_pool47_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0268 : BasePool := (.node gPool6p47_pool47_part_0264
    gPool6p47_pool47_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0269 : BasePool := (.node gPool6p47_pool47_part_0261
    gPool6p47_pool47_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0270 : BasePool := (.leaf ⟨((-2425, -140, 7900), (724,
    8225,
    368), (-7868, 800,
    -2401)), 4, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0271 : BasePool := (.leaf ⟨((3583, 5480, -5044), (-7400,
    1985, -3100), (-844, 5860,
    5767)), 4, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0272 : BasePool := (.node gPool6p47_pool47_part_0270
    gPool6p47_pool47_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0273 : BasePool := (.leaf ⟨((-959, -7420, 3512), (-4988,
    3335, 5684), (-6520,
    -1460, -4865)), 4, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0274 : BasePool := (.leaf ⟨((2495, -5060, 6040), (-7876,
    -1415, 2068), (-232,
    -6380, -5249)), 4, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0275 : BasePool := (.node gPool6p47_pool47_part_0273
    gPool6p47_pool47_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0276 : BasePool := (.node gPool6p47_pool47_part_0272
    gPool6p47_pool47_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0277 : BasePool := (.leaf ⟨((-1889, -2500, -7648),
    (-3748,
    7225,
    -1436), (7120, 3140, -2785)), 4, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0278 : BasePool := (.leaf ⟨((3745, -640, 7340), (-4144,
    6625, 2692),
    (-6092, -4900, 2681)), 4, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0279 : BasePool := (.node gPool6p47_pool47_part_0277
    gPool6p47_pool47_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0280 : BasePool := (.leaf ⟨((-7615, -1340, 2920), (2876,
    505, 7732),
    (-1432, 8140, 1)), 4, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0281 : BasePool := (.leaf ⟨((2689, -3160, 7148), (3352,
    7295, 1964), (-7060,
    2260, 3655)), 4, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0282 : BasePool := (.node gPool6p47_pool47_part_0280
    gPool6p47_pool47_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0283 : BasePool := (.node gPool6p47_pool47_part_0279
    gPool6p47_pool47_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0284 : BasePool := (.node gPool6p47_pool47_part_0276
    gPool6p47_pool47_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0285 : BasePool := (.node gPool6p47_pool47_part_0269
    gPool6p47_pool47_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0286 : BasePool := (.leaf ⟨((-1207, -80, 8176),
    (7760, -2615, 1120), (2576, 7840, 457)), 4, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0287 : BasePool := (.leaf ⟨((7105, -2140, -3640), (1508,
    -5369, 6100), (-3944, -5908, -4225)), 4, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0288 : BasePool := (.node gPool6p47_pool47_part_0286
    gPool6p47_pool47_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0289 : BasePool := (.leaf ⟨((2785, 6320, -4540),
    (4192, -5281, -4780), (-6556, -692, -4985)), 4, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0290 : BasePool := (.leaf ⟨((-185, 3380, -7540),
    (6292, -4831, -2320), (-5356, -5792, -2465)), 4, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0291 : BasePool := (.node gPool6p47_pool47_part_0289
    gPool6p47_pool47_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0292 : BasePool := (.node gPool6p47_pool47_part_0288
    gPool6p47_pool47_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0293 : BasePool := (.leaf ⟨((-1633,
    2044, 7840), (3556, 7367, -1180), (-7280, 3140, -2335)), 4, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0294 : BasePool := (.leaf ⟨((-2143, 6124,
    -5120), (4876, -3193, -5860), (-6320, -4540, -2785)), 4, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0295 : BasePool := (.node gPool6p47_pool47_part_0293
    gPool6p47_pool47_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0296 : BasePool := (.leaf ⟨((-8095,
    160, 1660), (848, -6689, 4780), (1436, 4852, 6535)), 4, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0297 : BasePool := (.leaf ⟨((1663, -4984,
    6380), (-3416, -6337, -4060), (7340, -1820, -3335)), 4, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0298 : BasePool := (.node gPool6p47_pool47_part_0296
    gPool6p47_pool47_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0299 : BasePool := (.node gPool6p47_pool47_part_0295
    gPool6p47_pool47_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0300 : BasePool := (.node gPool6p47_pool47_part_0292
    gPool6p47_pool47_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0301 : BasePool := (.leaf ⟨((-4865, -5080, 4340), (5288,
    -6209, -1340), (4084, 1988, 6905)), 4, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0302 : BasePool := (.leaf ⟨((2825, 6952, -3464), (-7400,
    1289, -3448), (-2360, 4280, 6665)), 4, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0303 : BasePool := (.node gPool6p47_pool47_part_0301
    gPool6p47_pool47_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0304 : BasePool := (.leaf ⟨((-1145, 692, 8156), (8140,
    -769,
    1208), (860, 8200, -575)), 4, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0305 : BasePool := (.leaf ⟨((2615, 5536, -5552), (4640,
    3625, 5800), (6320, -4952, -1961)), 4, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0306 : BasePool := (.node gPool6p47_pool47_part_0304
    gPool6p47_pool47_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0307 : BasePool := (.node gPool6p47_pool47_part_0303
    gPool6p47_pool47_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0308 : BasePool := (.leaf ⟨((-6265, -4508, 2956), (-1180,
    5569, 5992), (-5260, 4120, -4865)), 4, 5,
    8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0309 : BasePool := (.leaf ⟨((-6815, -3364, 3248), (4540,
    -3385, 6020), (-1120, 6748, 4639)), 4, 5, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0310 : BasePool := (.node gPool6p47_pool47_part_0308
    gPool6p47_pool47_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0311 : BasePool := (.leaf ⟨((185, -1820, -8060), (1820,
    7873, -1736), (8060, -1736, 577)), 4, 5, 10,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0312 : BasePool := (.leaf ⟨((-1495, 2176, -7832), (-5440,
    -6185, -680), (-6040, 5032, 2551)), 4, 5, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0313 : BasePool := (.node gPool6p47_pool47_part_0311
    gPool6p47_pool47_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0314 : BasePool := (.node gPool6p47_pool47_part_0310
    gPool6p47_pool47_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0315 : BasePool := (.node gPool6p47_pool47_part_0307
    gPool6p47_pool47_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0316 : BasePool := (.node gPool6p47_pool47_part_0300
    gPool6p47_pool47_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0317 : BasePool := (.node gPool6p47_pool47_part_0285
    gPool6p47_pool47_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0318 : BasePool := (.leaf ⟨((6905, 4276, -1532), (4460,
    -5855,
    3760), (860, -3968, -7199)), 4, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0319 : BasePool := (.leaf ⟨((-7945, -872, 2104), (-1960,
    -1271,
    -7928), (1160, -8120, 1015)), 4, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0320 : BasePool := (.node gPool6p47_pool47_part_0318
    gPool6p47_pool47_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0321 : BasePool := (.leaf ⟨((-6625, -4304, 2428), (4640,
    -6815, 580), (1700, 1828, 7879)), 4, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0322 : BasePool := (.leaf ⟨((-2695, 3364, -7052), (3740,
    7105,
    1960), (6860, -2552, -3839)), 4, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0323 : BasePool := (.node gPool6p47_pool47_part_0321
    gPool6p47_pool47_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0324 : BasePool := (.node gPool6p47_pool47_part_0320
    gPool6p47_pool47_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0325 : BasePool := (.leaf ⟨((-2015, 500, 8000), (6700,
    -4423, 1964), (4400, 6964, 673)), 4, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0326 : BasePool := (.leaf ⟨((265, -1336, -8152), (7160,
    4105,
    -440), (4120, -7048, 1289)), 4, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0327 : BasePool := (.node gPool6p47_pool47_part_0325
    gPool6p47_pool47_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0328 : BasePool := (.leaf ⟨((-6185, 1688, 5216), (2920,
    -5641,
    5288), (4640, 5800, 3625)), 4, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0329 : BasePool := (.leaf ⟨((-65, -2044, -8008), (1540,
    7865, -2020),
    (8120, -1508, 319)), 4, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0330 : BasePool := (.node gPool6p47_pool47_part_0328
    gPool6p47_pool47_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0331 : BasePool := (.node gPool6p47_pool47_part_0327
    gPool6p47_pool47_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0332 : BasePool := (.node gPool6p47_pool47_part_0324
    gPool6p47_pool47_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0333 : BasePool := (.leaf ⟨((4255, 7004, -1072),
    (-4540, 3655, 5860), (5440, -2428, 5729)), 4, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0334 : BasePool := (.leaf ⟨((6985, 4400, -400), (3280,
    -4663, 5984), (2960, -5216, -5687)), 4, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0335 : BasePool := (.node gPool6p47_pool47_part_0333
    gPool6p47_pool47_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0336 : BasePool := (.leaf ⟨((-7895, 1856, 1592),
    (-640, 3625, -7400), (-2360, -7192, -3319)), 4, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0337 : BasePool := (.leaf ⟨((1805, -2090, -7790),
    (-7942, 931, -2090), (1406, 7942, -1805)), 4, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0338 : BasePool := (.node gPool6p47_pool47_part_0336
    gPool6p47_pool47_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0339 : BasePool := (.node gPool6p47_pool47_part_0335
    gPool6p47_pool47_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0340 : BasePool := (.leaf ⟨((6403, -1330,
    -5054), (-1330, 7315, -3610), (5054, 3610, 5453)), 3, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0341 : BasePool := (.leaf ⟨((-265, -4120,
    -7160), (-5960, -4865, 3020), (-5720, 5260, -2815)), 2, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0342 : BasePool := (.node gPool6p47_pool47_part_0340
    gPool6p47_pool47_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0343 : BasePool := (.leaf ⟨((-2015,
    2720, 7540), (1760, 7735, -2320), (-7820, 1040, -2465)), 3, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0344 : BasePool := (.leaf ⟨((5695, 1960,
    5660), (-1240, -7255, 3760), (5860, -3440, -4705)), 2, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0345 : BasePool := (.node gPool6p47_pool47_part_0343
    gPool6p47_pool47_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0346 : BasePool := (.node gPool6p47_pool47_part_0342
    gPool6p47_pool47_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0347 : BasePool := (.node gPool6p47_pool47_part_0339
    gPool6p47_pool47_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0348 : BasePool := (.node gPool6p47_pool47_part_0332
    gPool6p47_pool47_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0349 : BasePool := (.leaf ⟨((-1375, -3500, 7360), (-6700,
    4735, 1000), (-4640, -5800, -3625)), 4, 0, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0350 : BasePool := (.leaf ⟨((-1345, 1240, -8060), (-1240,
    -8105, -1040), (-8060, 1040, 1505)), 4, 0, 6,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0351 : BasePool := (.node gPool6p47_pool47_part_0349
    gPool6p47_pool47_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0352 : BasePool := (.leaf ⟨((6909, -4410, -1062), (-4230,
    -5565, -4410), (1638, 4230, -6909)), 0, 3,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0353 : BasePool := (.leaf ⟨((2157, 7074, 3690), (270,
    -3885,
    7290), (7974, -1782, -1245)), 0, 4, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0354 : BasePool := (.node gPool6p47_pool47_part_0352
    gPool6p47_pool47_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0355 : BasePool := (.node gPool6p47_pool47_part_0351
    gPool6p47_pool47_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0356 : BasePool := (.leaf ⟨((3555, 3102, 6786), (2610,
    6525,
    -4350), (-6990, 4014, 1827)),
    0, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0357 : BasePool := (.leaf ⟨((7265, 2300, -3200), (2300,
    2975, 7360), (3200, -7360, 1975)), 2, 0,
    15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0358 : BasePool := (.node gPool6p47_pool47_part_0356
    gPool6p47_pool47_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0359 : BasePool := (.leaf ⟨((6909, -1638, -4230), (1062,
    -6909, 4410), (-4410, -4230, -5565)),
    0, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0360 : BasePool := (.leaf ⟨((-3885, -4590, 5670), (-4158,
    -3885, -5994), (5994, -5670, -483)), 0,
    2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0361 : BasePool := (.node gPool6p47_pool47_part_0359
    gPool6p47_pool47_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0362 : BasePool := (.node gPool6p47_pool47_part_0358
    gPool6p47_pool47_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0363 : BasePool := (.node gPool6p47_pool47_part_0355
    gPool6p47_pool47_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0364 : BasePool := (.leaf ⟨((-1341, 5670, -5862), (5370,
    5085, 3690), (6138,
    -3210, -4509)), 0, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0365 : BasePool := (.leaf ⟨((6867, -4230, -1806), (294,
    -2835, 7758), (-4590,
    -6510, -2205)), 0, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0366 : BasePool := (.node gPool6p47_pool47_part_0364
    gPool6p47_pool47_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0367 : BasePool := (.leaf ⟨((5085, 270, 6510), (-834,
    -8163,
    990), (6462,
    -1266, -4995)), 0, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0368 : BasePool := (.leaf ⟨((4131, -3858, 6030), (-6642,
    531, 4890), (-2670, -7290,
    -2835)), 0, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0369 : BasePool := (.node gPool6p47_pool47_part_0367
    gPool6p47_pool47_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0370 : BasePool := (.node gPool6p47_pool47_part_0366
    gPool6p47_pool47_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0371 : BasePool := (.leaf ⟨((-435, -6786, -4698), (-3870,
    4323, -5886),
    (7290, 1890, -3405)), 0, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0372 : BasePool := (.leaf ⟨((-1245, 3618, 7326), (6210,
    5235, -1530),
    (-5310, 5274, -3507)), 0, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0373 : BasePool := (.node gPool6p47_pool47_part_0371
    gPool6p47_pool47_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0374 : BasePool := (.leaf ⟨((3937, -860, 7216), (-5060,
    -6215,
    2020), (5216, -5380, -3487)), 1, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0375 : BasePool := (.leaf ⟨((-6847, -2500, 3896), (-4540,
    4985,
    -4780), (-904, -6100, -5503)), 1, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0376 : BasePool := (.node gPool6p47_pool47_part_0374
    gPool6p47_pool47_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0377 : BasePool := (.node gPool6p47_pool47_part_0373
    gPool6p47_pool47_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0378 : BasePool := (.node gPool6p47_pool47_part_0370
    gPool6p47_pool47_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0379 : BasePool := (.node gPool6p47_pool47_part_0363
    gPool6p47_pool47_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0380 : BasePool := (.node gPool6p47_pool47_part_0348
    gPool6p47_pool47_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0381 : BasePool := (.node gPool6p47_pool47_part_0317
    gPool6p47_pool47_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0382 : BasePool := (.leaf ⟨((1343, 1700, 7976), (7900,
    1735,
    -1700), (-2024, 7900, -1343)), 1, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0383 : BasePool := (.leaf ⟨((-127, -7864, 2540), (-8264,
    127, -20), (-20, -2540, -7865)), 1, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0384 : BasePool := (.node gPool6p47_pool47_part_0382
    gPool6p47_pool47_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0385 : BasePool := (.leaf ⟨((-5113, 5684, 3140), (-3916,
    -5887, 4280), (5180, 1160, 6335)), 1, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0386 : BasePool := (.leaf ⟨((385,
    -3080, 7660), (-7592, 2881, 1540), (-3244, -7108, -2695)), 1, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0387 : BasePool := (.node gPool6p47_pool47_part_0385
    gPool6p47_pool47_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0388 : BasePool := (.node gPool6p47_pool47_part_0384
    gPool6p47_pool47_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0389 : BasePool := (.leaf ⟨((4295, -5860, -3940), (-4348,
    1439, -6880), (5564, 5648, -2335)), 1, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0390 : BasePool := (.leaf ⟨((2785, 580, -7760), (-7780,
    377,
    -2764), (160, 8236, 673)), 1, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0391 : BasePool := (.node gPool6p47_pool47_part_0389
    gPool6p47_pool47_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0392 : BasePool := (.leaf ⟨((2815, 3448, 6964), (-1880,
    7489, -2948), (-7540, -580, 3335)), 1, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0393 : BasePool := (.leaf ⟨((3935, -6220, 3760), (-6572,
    -4871, -1180), (3104, -2428, -7265)), 2, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0394 : BasePool := (.node gPool6p47_pool47_part_0392
    gPool6p47_pool47_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0395 : BasePool := (.node gPool6p47_pool47_part_0391
    gPool6p47_pool47_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0396 : BasePool := (.node gPool6p47_pool47_part_0388
    gPool6p47_pool47_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0397 : BasePool := (.leaf ⟨((-479, -7472, 3500), (-7840,
    1505, 2140), (-2572, -3196, -7175)), 2, 1,
    6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0398 : BasePool := (.leaf ⟨((1799, -4540, -6668), (7868,
    2495, 424), (1780, -6440, 4865)), 2, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0399 : BasePool := (.node gPool6p47_pool47_part_0397
    gPool6p47_pool47_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0400 : BasePool := (.leaf ⟨((1705, -5240, -6160), (-1288,
    -6391, 5080), (-7984, -88, -2135)), 2, 4, 10,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0401 : BasePool := (.leaf ⟨((-4537, -1684, 6700), (-1516,
    8063, 1000), (-6740, -680, -4735)), 2, 4, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0402 : BasePool := (.node gPool6p47_pool47_part_0400
    gPool6p47_pool47_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0403 : BasePool := (.node gPool6p47_pool47_part_0399
    gPool6p47_pool47_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0404 : BasePool := (.leaf ⟨((-7745, 232, 2876), (-2360,
    -5249, -5932), (1660, -6380, 4985)),
    2, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0405 : BasePool := (.leaf ⟨((-1735, 7340, -3380), (-6100,
    -3457, -4376), (-5300, 1576, 6143)), 2, 5,
    8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0406 : BasePool := (.node gPool6p47_pool47_part_0404
    gPool6p47_pool47_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0407 : BasePool := (.leaf ⟨((-3935, 5440, 4820), (-3760,
    3167, -6644), (-6220, -5356, 967)), 2,
    5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0408 : BasePool := (.leaf ⟨((-2815, 776, 7732), (-7160,
    -3455, -2260), (3020, -7468, 1849)), 2, 6, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0409 : BasePool := (.node gPool6p47_pool47_part_0407
    gPool6p47_pool47_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0410 : BasePool := (.node gPool6p47_pool47_part_0406
    gPool6p47_pool47_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0411 : BasePool := (.node gPool6p47_pool47_part_0403
    gPool6p47_pool47_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0412 : BasePool := (.node gPool6p47_pool47_part_0396
    gPool6p47_pool47_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0413 : BasePool := (.leaf ⟨((3457, 4376, 6100), (1576,
    6143,
    -5300), (-7340,
    3380, 1735)), 3, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0414 : BasePool := (.leaf ⟨((7895, 160, -2440), (-2272,
    3529, -7120), (904, 7472,
    3415)), 3, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0415 : BasePool := (.node gPool6p47_pool47_part_0413
    gPool6p47_pool47_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0416 : BasePool := (.leaf ⟨((-3937, -5216, 5060), (7216,
    -3487, 2020), (860, 5380,
    6215)), 3, 1, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0417 : BasePool := (.leaf ⟨((5831, -4508, 3740), (-5660,
    -5695, 1960), (1508, -3944,
    -7105)), 3, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0418 : BasePool := (.node gPool6p47_pool47_part_0416
    gPool6p47_pool47_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0419 : BasePool := (.node gPool6p47_pool47_part_0415
    gPool6p47_pool47_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0420 : BasePool := (.leaf ⟨((1535, -2408, -7756), (8120,
    319, 1508),
    (-140, -7900, 2425)), 3, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0421 : BasePool := (.leaf ⟨((-7865, -2044, -1508),
    (-1540,
    -65, 8120), (-2020,
    8008, -319)), 3, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0422 : BasePool := (.node gPool6p47_pool47_part_0420
    gPool6p47_pool47_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0423 : BasePool := (.leaf ⟨((7937, 1816, 1420), (-1784,
    8063, -340), (-1460,
    20, 8135)), 4, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0424 : BasePool := (.leaf ⟨((-1751, -4768, -6520),
    (-6880,
    -2615, 3760), (-4232, 6224,
    -3415)), 4, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0425 : BasePool := (.node gPool6p47_pool47_part_0423
    gPool6p47_pool47_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0426 : BasePool := (.node gPool6p47_pool47_part_0422
    gPool6p47_pool47_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0427 : BasePool := (.node gPool6p47_pool47_part_0419
    gPool6p47_pool47_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0428 : BasePool := (.leaf ⟨((185, -1820, -8060), (7228,
    -3871,
    1040), (-4004, -7072, 1505)), 4, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0429 : BasePool := (.leaf ⟨((1799, 7732, -2300), (-3500,
    -1375,
    -7360), (-7268, 2576, 2975)), 4, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0430 : BasePool := (.node gPool6p47_pool47_part_0428
    gPool6p47_pool47_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0431 : BasePool := (.leaf ⟨((-6089, 2048, -5200), (640,
    7895, 2360), (5552, 1336, -5975)), 4, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0432 : BasePool := (.leaf ⟨((-3167, -3760, 6644), (5440,
    3935,
    4820), (-5356, 6220, 967)), 4, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0433 : BasePool := (.node gPool6p47_pool47_part_0431
    gPool6p47_pool47_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0434 : BasePool := (.node gPool6p47_pool47_part_0430
    gPool6p47_pool47_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0435 : BasePool := (.leaf ⟨((3335, 5860, 4780), (-7076,
    575, 4232), (2668, -5800, 5249)), 4, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0436 : BasePool := (.leaf ⟨((-2111, -3940, -6952), (3548,
    -6905,
    2836), (-7160, -2260, 3455)), 4, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0437 : BasePool := (.node gPool6p47_pool47_part_0435
    gPool6p47_pool47_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0438 : BasePool := (.leaf ⟨((-319, 7900, -2408), (-1508,
    -2425, -7756), (-8120, 140, 1535)), 4, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0439 : BasePool := (.leaf ⟨((-1975, -1856, -7808),
    (-7360,
    3625, 1000), (3200, 7192, -2519)), 4, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0440 : BasePool := (.node gPool6p47_pool47_part_0438
    gPool6p47_pool47_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0441 : BasePool := (.node gPool6p47_pool47_part_0437
    gPool6p47_pool47_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0442 : BasePool := (.node gPool6p47_pool47_part_0434
    gPool6p47_pool47_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0443 : BasePool := (.node gPool6p47_pool47_part_0427
    gPool6p47_pool47_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0444 : BasePool := (.node gPool6p47_pool47_part_0412
    gPool6p47_pool47_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0445 : BasePool := (.leaf ⟨((1025, -7112, 4084), (8200,
    959,
    -388), (-140, 4100, 7175)), 4, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0446 : BasePool := (.leaf ⟨((-6185,
    -1504, -5272), (160, 7895, -2440), (5480, -1928, -5879)), 4, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0447 : BasePool := (.node gPool6p47_pool47_part_0445
    gPool6p47_pool47_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0448 : BasePool := (.leaf ⟨((2465, -7424, 2668), (1040,
    -2465, -7820), (7820, 2668, 199)), 4, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0449 : BasePool := (.leaf ⟨((-265,
    -5720, -5960), (1000, 5897, -5704), (8200, -904, 503)), 4, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0450 : BasePool := (.node gPool6p47_pool47_part_0448
    gPool6p47_pool47_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0451 : BasePool := (.node gPool6p47_pool47_part_0447
    gPool6p47_pool47_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0452 : BasePool := (.leaf ⟨((2495, 2428, -7496), (5060,
    -6521, -428), (-6040, -4460, -3455)), 4, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0453 : BasePool := (.leaf ⟨((-545, 7412, -3616), (340,
    3641,
    7412), (8240, 340, -545)), 4, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0454 : BasePool := (.node gPool6p47_pool47_part_0452
    gPool6p47_pool47_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0455 : BasePool := (.leaf ⟨((-2015, -2720, 7540), (-1760,
    7735, 2320), (-7820, -1040, -2465)), 1, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0456 : BasePool := (.leaf ⟨((1015, -1160, 8120), (-6680,
    -4865, 140), (4760, -6580, -1535)), 2, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0457 : BasePool := (.node gPool6p47_pool47_part_0455
    gPool6p47_pool47_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0458 : BasePool := (.node gPool6p47_pool47_part_0454
    gPool6p47_pool47_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0459 : BasePool := (.node gPool6p47_pool47_part_0451
    gPool6p47_pool47_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0460 : BasePool := (.leaf ⟨((-3837, 7290, -666), (-6966,
    -3405, 2862), (2250, 1890, 7725)), 0, 2,
    4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0461 : BasePool := (.leaf ⟨((4345, 5740, 4060), (4060,
    -5945, 4060), (5740, -140, -5945)), 1, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0462 : BasePool := (.node gPool6p47_pool47_part_0460
    gPool6p47_pool47_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0463 : BasePool := (.leaf ⟨((-2335, 7280, 3140), (3760,
    -1865, 7120), (6980, 3440, -2785)), 1, 0, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0464 : BasePool := (.leaf ⟨((3335, 6380, 4060), (-5060,
    -1415, 6380), (5620, -5060, 3335)), 2, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0465 : BasePool := (.node gPool6p47_pool47_part_0463
    gPool6p47_pool47_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0466 : BasePool := (.node gPool6p47_pool47_part_0462
    gPool6p47_pool47_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0467 : BasePool := (.leaf ⟨((991, 6100, 5488), (-6412,
    4025,
    -3316), (-5120, -3860, 5215)), 1, 2,
    4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0468 : BasePool := (.leaf ⟨((-5825, -3356, -4808), (-860,
    -6215, 5380), (-5800, 4292, 4031)), 1, 5, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0469 : BasePool := (.node gPool6p47_pool47_part_0467
    gPool6p47_pool47_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0470 : BasePool := (.leaf ⟨((385, 1960, -8020), (-4280,
    6913, 1484), (7060, 4084, 1337)), 2, 5, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0471 : BasePool := (.leaf ⟨((1025, 1000, -8140), (5032,
    6401, 1420), (6476, -5132, 185)), 3, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0472 : BasePool := (.node gPool6p47_pool47_part_0470
    gPool6p47_pool47_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0473 : BasePool := (.node gPool6p47_pool47_part_0469
    gPool6p47_pool47_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0474 : BasePool := (.node gPool6p47_pool47_part_0466
    gPool6p47_pool47_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0475 : BasePool := (.node gPool6p47_pool47_part_0459
    gPool6p47_pool47_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0476 : BasePool := (.leaf ⟨((-3059, -6650, 3838), (-7562,
    3325, -266), (-1330, -3610,
    -7315)), 1, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0477 : BasePool := (.leaf ⟨((-5795, -190, -5890), (4978,
    -4579, -4750), (-3154, -6878,
    3325)), 4, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0478 : BasePool := (.node gPool6p47_pool47_part_0476
    gPool6p47_pool47_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0479 : BasePool := (.leaf ⟨((575, 2360, 7900), (-2104,
    -7615, 2428), (7972, -2180,
    71)), 2, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0480 : BasePool := (.leaf ⟨((4991, -6100, 2488), (-1388,
    -4025, -7084), (6440, 3860,
    -3455)), 2, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0481 : BasePool := (.node gPool6p47_pool47_part_0479
    gPool6p47_pool47_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0482 : BasePool := (.node gPool6p47_pool47_part_0478
    gPool6p47_pool47_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0483 : BasePool := (.leaf ⟨((-2233, 7844, -1340), (-6844,
    -1183, 4480),
    (4060, 2320, 6815)), 2, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0484 : BasePool := (.leaf ⟨((4985, 3020, 5860), (-4108,
    7169, -200), (-5156,
    -2792, 5825)), 2, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0485 : BasePool := (.node gPool6p47_pool47_part_0483
    gPool6p47_pool47_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0486 : BasePool := (.leaf ⟨((-5335, -3520, -5240), (640,
    -7127, 4136),
    (-6280, 2264, 4873)), 2, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0487 : BasePool := (.leaf ⟨((-7361, 3752, 220), (-280,
    -65,
    -8260), (-3748,
    -7364, 185)), 3, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0488 : BasePool := (.node gPool6p47_pool47_part_0486
    gPool6p47_pool47_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0489 : BasePool := (.node gPool6p47_pool47_part_0485
    gPool6p47_pool47_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0490 : BasePool := (.node gPool6p47_pool47_part_0482
    gPool6p47_pool47_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0491 : BasePool := (.leaf ⟨((-5887, -116, -5800), (-3316,
    -6713, 3500), (-4760, 4820, 4735)), 3, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0492 : BasePool := (.leaf ⟨((-5369, -5908, 2140), (-6100,
    4225, -3640), (1508, -3944, -7105)), 3, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0493 : BasePool := (.node gPool6p47_pool47_part_0491
    gPool6p47_pool47_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0494 : BasePool := (.leaf ⟨((6985, -2320, -3760),
    (-4112, -841, -7120), (1616, 7888, -1865)), 4, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0495 : BasePool := (.leaf ⟨((6185, 3160, 4480), (5464,
    -4105, -4648), (448, 6440, -5161)), 4, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0496 : BasePool := (.node gPool6p47_pool47_part_0494
    gPool6p47_pool47_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0497 : BasePool := (.node gPool6p47_pool47_part_0493
    gPool6p47_pool47_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0498 : BasePool := (.leaf ⟨((377, 6364, 5260),
    (3364, -4927, 5720), (7540, 1880, -2815)), 4, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0499 : BasePool := (.leaf ⟨((3625, -1000, -7360), (7192,
    2519, 3200), (1856, -7808, 1975)), 4, 4, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0500 : BasePool := (.node gPool6p47_pool47_part_0498
    gPool6p47_pool47_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0501 : BasePool := (.leaf ⟨((-6215, -5260, -1420),
    (2540, -4703, 6304), (-4820, 4304, 5153)), 4, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0502 : BasePool := (.leaf ⟨((-4579, 6878, 190), (4750,
    3325, -5890), (-4978, -3154, -5795)), 2, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0503 : BasePool := (.node gPool6p47_pool47_part_0501
    gPool6p47_pool47_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0504 : BasePool := (.node gPool6p47_pool47_part_0500
    gPool6p47_pool47_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0505 : BasePool := (.node gPool6p47_pool47_part_0497
    gPool6p47_pool47_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0506 : BasePool := (.node gPool6p47_pool47_part_0490
    gPool6p47_pool47_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0507 : BasePool := (.node gPool6p47_pool47_part_0475
    gPool6p47_pool47_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0508 : BasePool := (.node gPool6p47_pool47_part_0444
    gPool6p47_pool47_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0509 : BasePool := (.node gPool6p47_pool47_part_0381
    gPool6p47_pool47_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p47_pool47_part_0510 : BasePool := (.node gPool6p47_pool47_part_0254
    gPool6p47_pool47_part_0509)

/-- Generated certificate root. -/
noncomputable def pool47 : BasePool := gPool6p47_pool47_part_0510

theorem pool47_ok : poolValid 19 29 dirs19 dirs29 pool47 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
