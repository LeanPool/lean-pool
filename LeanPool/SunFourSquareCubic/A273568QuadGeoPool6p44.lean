/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p44 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool44` for the quad geo pool6p44 case. -/
noncomputable abbrev gPool6p44_pool44Part0000 : BasePool := (.leaf ⟨((-4927, 3364, -5720), (6364,
    377, -5260), (-1880, -7540, -2815)), 4, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0001 : BasePool := (.leaf ⟨((71, 1828, -8060), (5860,
    -5695,
    -1240), (-5828, -5704, -1345)), 4, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0002 : BasePool := (.node gPool6p44_pool44Part0000
    gPool6p44_pool44Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0003 : BasePool := (.leaf ⟨((-7489, 3448, 580), (-1880,
    -2815, -7540), (-2948, -6964, 3335)), 4, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0004 : BasePool := (.leaf ⟨((-3871, 7072, -1820), (1040,
    -1505, -8060), (-7228, -4004, -185)), 4, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0005 : BasePool := (.node gPool6p44_pool44Part0003
    gPool6p44_pool44Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0006 : BasePool := (.node gPool6p44_pool44Part0002
    gPool6p44_pool44Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0007 : BasePool := (.leaf ⟨((-1961, 4952,
    6320), (-5800, 3625, -4640), (-5552, -5536, 2615)), 4, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0008 : BasePool := (.leaf ⟨((7879, -1828,
    1700), (-580, -6815, -4640), (2428, 4304, -6625)), 4, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0009 : BasePool := (.node gPool6p44_pool44Part0007
    gPool6p44_pool44Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0010 : BasePool := (.leaf ⟨((-1567,
    -1856, 7900), (944, -8033, -1700), (8060, 580, 1735)), 4, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0011 : BasePool := (.leaf ⟨((-2311, -2348,
    -7580), (7820, -2015, -1760), (-1348, -7664, 2785)), 4, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0012 : BasePool := (.node gPool6p44_pool44Part0010
    gPool6p44_pool44Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0013 : BasePool := (.node gPool6p44_pool44Part0009
    gPool6p44_pool44Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0014 : BasePool := (.node gPool6p44_pool44Part0006
    gPool6p44_pool44Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0015 : BasePool := (.leaf ⟨((-287, -16, -8260), (6016,
    5663,
    -220), (5660, -6020, -185)), 4, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0016 : BasePool := (.leaf ⟨((-1025, -1000, -8140),
    (-5032,
    -6401, 1420), (-6476, 5132, 185)), 4, 1, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0017 : BasePool := (.node gPool6p44_pool44Part0015
    gPool6p44_pool44Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0018 : BasePool := (.leaf ⟨((-3881, -3520, 6392), (1408,
    -7465, -3256), (7160, -440, 4105)), 4, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0019 : BasePool := (.leaf ⟨((-1289, 440, -8152), (7048,
    -4105, -1336), (-4120, -7160, 265)), 4, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0020 : BasePool := (.node gPool6p44_pool44Part0018
    gPool6p44_pool44Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0021 : BasePool := (.node gPool6p44_pool44Part0017
    gPool6p44_pool44Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0022 : BasePool := (.leaf ⟨((3905, -1340, -7160), (1156,
    8135, -892), (7192, -580, 4031)), 4, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0023 : BasePool := (.leaf ⟨((575, -860, 8200), (-8156,
    1145,
    692), (-1208, -8140, -769)), 4, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0024 : BasePool := (.node gPool6p44_pool44Part0022
    gPool6p44_pool44Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0025 : BasePool := (.leaf ⟨((5975, 3640, -4400), (-2744,
    7415, 2408), (5008, -280, 6569)), 4, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0026 : BasePool := (.leaf ⟨((4777, 1040, -6664), (-2800,
    7735, -800), (6136, 2720, 4823)), 4, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0027 : BasePool := (.node gPool6p44_pool44Part0025
    gPool6p44_pool44Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0028 : BasePool := (.node gPool6p44_pool44Part0024
    gPool6p44_pool44Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0029 : BasePool := (.node gPool6p44_pool44Part0021
    gPool6p44_pool44Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0030 : BasePool := (.node gPool6p44_pool44Part0014
    gPool6p44_pool44Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0031 : BasePool := (.leaf ⟨((-6559, 3280, -3812), (-2912,
    -7585, -1516), (-4100, 140,
    7175)), 4, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0032 : BasePool := (.leaf ⟨((199, 7820, -2668), (-2668,
    -2465, -7424), (-7820, 1040,
    2465)), 4, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0033 : BasePool := (.node gPool6p44_pool44Part0031
    gPool6p44_pool44Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0034 : BasePool := (.leaf ⟨((2183, -2540, -7556), (1420,
    -7585, 2960), (-7844,
    -2080, -1567)), 4, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0035 : BasePool := (.leaf ⟨((-1025, 140, -8200), (-4084,
    -7175, 388), (-7112,
    4100, 959)), 4, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0036 : BasePool := (.node gPool6p44_pool44Part0034
    gPool6p44_pool44Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0037 : BasePool := (.node gPool6p44_pool44Part0033
    gPool6p44_pool44Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0038 : BasePool := (.leaf ⟨((-1751, -6880, 4232), (-4768,
    -2615,
    -6224), (6520, -3760, -3415)), 4, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0039 : BasePool := (.leaf ⟨((-1705, -7160, 3760), (-1784,
    -3415,
    -7312), (7888, -2320, -841)), 4, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0040 : BasePool := (.node gPool6p44_pool44Part0038
    gPool6p44_pool44Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0041 : BasePool := (.leaf ⟨((-3071, 4340, -6328), (-7028,
    1145, 4196), (3080, 6940, 3265)), 4, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0042 : BasePool := (.leaf ⟨((2519, 1000, -7808), (7192,
    -3625,
    1856), (-3200, -7360, -1975)), 4, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0043 : BasePool := (.node gPool6p44_pool44Part0041
    gPool6p44_pool44Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0044 : BasePool := (.node gPool6p44_pool44Part0040
    gPool6p44_pool44Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0045 : BasePool := (.node gPool6p44_pool44Part0037
    gPool6p44_pool44Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0046 : BasePool := (.leaf ⟨((-5855, 1040,
    -5740), (5824, 1505, -5668), (332, -8060, -1799)), 4, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0047 : BasePool := (.leaf ⟨((377, -3140, 7636),
    (580, -7615, -3160), (8236, 680, -127)), 4, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0048 : BasePool := (.node gPool6p44_pool44Part0046
    gPool6p44_pool44Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0049 : BasePool := (.leaf ⟨((-671, 1340, -8128),
    (-8228, -505, 596), (-400, 8140, 1375)), 4, 2, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0050 : BasePool := (.leaf ⟨((4031, 5380, -4808), (4292,
    -6215, -3356), (-5800, -860, -5825)), 4, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0051 : BasePool := (.node gPool6p44_pool44Part0049
    gPool6p44_pool44Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0052 : BasePool := (.node gPool6p44_pool44Part0048
    gPool6p44_pool44Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0053 : BasePool := (.leaf ⟨((-3335, -4060,
    6380), (676, -7105, -4168), (7532, -1160, 3199)), 4, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0054 : BasePool := (.leaf ⟨((3233, 2320, -7244),
    (6880, 2465, 3860), (3244, -7540, -967)), 4, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0055 : BasePool := (.node gPool6p44_pool44Part0053
    gPool6p44_pool44Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0056 : BasePool := (.leaf ⟨((-5369, -1540, 6092),
    (892, 7745, 2744), (-6220, 2440, -4865)), 4, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0057 : BasePool := (.leaf ⟨((-4183, 3760, -6056), (7120,
    1865, -3760), (-344, -7120, -4183)), 4, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0058 : BasePool := (.node gPool6p44_pool44Part0056
    gPool6p44_pool44Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0059 : BasePool := (.node gPool6p44_pool44Part0055
    gPool6p44_pool44Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0060 : BasePool := (.node gPool6p44_pool44Part0052
    gPool6p44_pool44Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0061 : BasePool := (.node gPool6p44_pool44Part0045
    gPool6p44_pool44Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0062 : BasePool := (.node gPool6p44_pool44Part0030
    gPool6p44_pool44Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0063 : BasePool := (.leaf ⟨((1081, 4292, 6980), (2780,
    -6815, 3760), (7708, 1856, -2335)), 4, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0064 : BasePool := (.leaf ⟨((-2815, -1880, 7540), (3448,
    -7489, -580), (6964, 2948, 3335)), 4, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0065 : BasePool := (.node gPool6p44_pool44Part0063
    gPool6p44_pool44Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0066 : BasePool := (.leaf ⟨((3625, -5800, 4640), (-5288,
    -5641, -2920), (5216, -1688, -6185)), 4, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0067 : BasePool := (.leaf ⟨((-7415, -280, -3640), (-2408,
    6569, 4400), (2744, 5008, -5975)), 4, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0068 : BasePool := (.node gPool6p44_pool44Part0066
    gPool6p44_pool44Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0069 : BasePool := (.node gPool6p44_pool44Part0065
    gPool6p44_pool44Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0070 : BasePool := (.leaf ⟨((5345, -5060, 3760), (-5732,
    -1849, 5660), (-2624, -6268, -4705)), 4, 4, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0071 : BasePool := (.leaf ⟨((-7127, 4136, -640), (-2264,
    -4873, -6280), (-3520, -5240, 5335)), 4, 4, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0072 : BasePool := (.node gPool6p44_pool44Part0070
    gPool6p44_pool44Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0073 : BasePool := (.leaf ⟨((3839, -7052, 1960), (-6860,
    -2695, 3740), (-2552, -3364, -7105)), 4, 4,
    11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0074 : BasePool := (.leaf ⟨((-5215, 4720, -4340), (2272,
    -3871, -6940), (-5996, -5572, 1145)), 4, 4, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0075 : BasePool := (.node gPool6p44_pool44Part0073
    gPool6p44_pool44Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0076 : BasePool := (.node gPool6p44_pool44Part0072
    gPool6p44_pool44Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0077 : BasePool := (.node gPool6p44_pool44Part0069
    gPool6p44_pool44Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0078 : BasePool := (.leaf ⟨((8105, -1040, 1240), (-368,
    -7351, -3760), (1576, 3632,
    -7255)), 4, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0079 : BasePool := (.leaf ⟨((2681, 2692, -7340), (-4900,
    6625, 640), (6092, 4144, 3745)),
    4, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0080 : BasePool := (.node gPool6p44_pool44Part0078
    gPool6p44_pool44Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0081 : BasePool := (.leaf ⟨((-3193, -2876, 7060), (-1124,
    -7393, -3520), (7540, -2320,
    2465)), 4, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0082 : BasePool := (.leaf ⟨((7745, 2440, 1540), (88,
    -4609,
    6860), (2884, -6412, -4345)),
    4, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0083 : BasePool := (.node gPool6p44_pool44Part0081
    gPool6p44_pool44Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0084 : BasePool := (.node gPool6p44_pool44Part0080
    gPool6p44_pool44Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0085 : BasePool := (.leaf ⟨((-3319, 7192, -2360), (-7400,
    -3625, -640), (-1592,
    1856, 7895)), 4, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0086 : BasePool := (.leaf ⟨((1537, 5684, -5800), (5684,
    3463, 4900), (5800, -4900,
    -3265)), 4, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0087 : BasePool := (.node gPool6p44_pool44Part0085
    gPool6p44_pool44Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0088 : BasePool := (.leaf ⟨((-3199, -3668, -6680), (6100,
    -5575, 140), (-4568,
    -4876, 4865)), 4, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0089 : BasePool := (.leaf ⟨((-3497, -5104, 5480), (6896,
    -4553, 160), (2920, 4640,
    6185)), 4, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0090 : BasePool := (.node gPool6p44_pool44Part0088
    gPool6p44_pool44Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0091 : BasePool := (.node gPool6p44_pool44Part0087
    gPool6p44_pool44Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0092 : BasePool := (.node gPool6p44_pool44Part0084
    gPool6p44_pool44Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0093 : BasePool := (.node gPool6p44_pool44Part0077
    gPool6p44_pool44Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0094 : BasePool := (.leaf ⟨((-1705, -7160, 3760), (8072,
    -1271, 1240), (-496, 3928, 7255)), 4, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0095 : BasePool := (.leaf ⟨((1375, -400, -8140), (-8128,
    -671,
    -1340), (-596, 8228, -505)), 4, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0096 : BasePool := (.node gPool6p44_pool44Part0094
    gPool6p44_pool44Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0097 : BasePool := (.leaf ⟨((1975, -4288, -6784), (8000,
    1609,
    1312), (640, -6880, 4535)), 4, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0098 : BasePool := (.leaf ⟨((5575, 2156, 5708), (140,
    -7775,
    2800),
    (6100, -1792, -5281)), 4, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0099 : BasePool := (.node gPool6p44_pool44Part0097
    gPool6p44_pool44Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0100 : BasePool := (.node gPool6p44_pool44Part0096
    gPool6p44_pool44Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0101 : BasePool := (.leaf ⟨((-2015, 500, 8000), (-6100,
    -5447, -1196), (5200, -6196, 1697)), 4, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0102 : BasePool := (.leaf ⟨((2465, -1040, -7820), (4640,
    6817,
    556), (6380, -4556, 2617)), 4, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0103 : BasePool := (.node gPool6p44_pool44Part0101
    gPool6p44_pool44Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0104 : BasePool := (.leaf ⟨((6905, -4508, 556), (4540,
    6881,
    -592), (-140, 800, 8225)), 4, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0105 : BasePool := (.leaf ⟨((1505, 976, 8068), (-7840,
    2335,
    1180),
    (-2140, -7868, 1351)), 4, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0106 : BasePool := (.node gPool6p44_pool44Part0104
    gPool6p44_pool44Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0107 : BasePool := (.node gPool6p44_pool44Part0103
    gPool6p44_pool44Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0108 : BasePool := (.node gPool6p44_pool44Part0100
    gPool6p44_pool44Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0109 : BasePool := (.leaf ⟨((5855, -332, 5824),
    (5740, 1799, -5668), (-1040, 8060, 1505)), 4, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0110 : BasePool := (.leaf ⟨((-5975, 2744, -5008),
    (3640, 7415, -280), (4400, -2408, -6569)), 4, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0111 : BasePool := (.node gPool6p44_pool44Part0109
    gPool6p44_pool44Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0112 : BasePool := (.leaf ⟨((65, -6776, 4732),
    (-3640, 4225, 6100), (-7420, -2132, -2951)), 4, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0113 : BasePool := (.leaf ⟨((3935, 592, -7244),
    (-2720, -7519, -2092), (-6740, 3380, -3385)), 4, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0114 : BasePool := (.node gPool6p44_pool44Part0112
    gPool6p44_pool44Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0115 : BasePool := (.node gPool6p44_pool44Part0111
    gPool6p44_pool44Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0116 : BasePool := (.leaf ⟨((6335,
    -2564, 4648), (3140, -4025, -6500), (4280, 6748, -2111)), 4, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0117 : BasePool := (.leaf ⟨((-8135, -340,
    -1420), (-20, 8063, -1816), (1460, -1784, -7937)), 4, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0118 : BasePool := (.node gPool6p44_pool44Part0116
    gPool6p44_pool44Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0119 : BasePool := (.leaf ⟨((-3335,
    6380, -4060), (-7340, -1663, 3416), (1820, 4984, 6337)), 4, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0120 : BasePool := (.leaf ⟨((2335, 5648,
    5564), (6880, 1439, -4348), (-3940, 5860, -4295)), 4, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0121 : BasePool := (.node gPool6p44_pool44Part0119
    gPool6p44_pool44Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0122 : BasePool := (.node gPool6p44_pool44Part0118
    gPool6p44_pool44Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0123 : BasePool := (.node gPool6p44_pool44Part0115
    gPool6p44_pool44Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0124 : BasePool := (.node gPool6p44_pool44Part0108
    gPool6p44_pool44Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0125 : BasePool := (.node gPool6p44_pool44Part0093
    gPool6p44_pool44Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0126 : BasePool := (.node gPool6p44_pool44Part0062
    gPool6p44_pool44Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0127 : BasePool := (.leaf ⟨((-1985, -3556, -7192), (4060,
    5945, -4060), (6920, -4508, 319)),
    4, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0128 : BasePool := (.leaf ⟨((-8095, -1232, -1124), (-640,
    -2849, 7732), (-1540, 7660, 2695)), 4, 6,
    11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0129 : BasePool := (.node gPool6p44_pool44Part0127
    gPool6p44_pool44Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0130 : BasePool := (.leaf ⟨((-377, -580, -8236), (-7540,
    -3335, 580), (-3364, 7540, -377)), 4,
    2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0131 : BasePool := (.leaf ⟨((3335, 6380, 4060), (-4988,
    5191, -4060), (-5684, -812, 5945)), 2, 1, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0132 : BasePool := (.node gPool6p44_pool44Part0130
    gPool6p44_pool44Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0133 : BasePool := (.node gPool6p44_pool44Part0129
    gPool6p44_pool44Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0134 : BasePool := (.leaf ⟨((6403, 5054, 1330), (-5054,
    5453, 3610), (1330, -3610, 7315)), 3,
    1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0135 : BasePool := (.leaf ⟨((3325, 6650, 3610), (-7562,
    3059, 1330), (-266, -3838, 7315)), 3, 1, 0,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0136 : BasePool := (.node gPool6p44_pool44Part0134
    gPool6p44_pool44Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0137 : BasePool := (.leaf ⟨((-1805, -5890, -5510), (4978,
    3629, -5510), (6346, -4522, 2755)), 3, 1,
    0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0138 : BasePool := (.leaf ⟨((1805, 2090, 7790), (7942,
    931,
    -2090), (-1406, 7942, -1805)), 1, 1, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0139 : BasePool := (.node gPool6p44_pool44Part0137
    gPool6p44_pool44Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0140 : BasePool := (.node gPool6p44_pool44Part0136
    gPool6p44_pool44Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0141 : BasePool := (.node gPool6p44_pool44Part0133
    gPool6p44_pool44Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0142 : BasePool := (.leaf ⟨((6403, 1330, 5054), (1330,
    7315,
    -3610), (-5054, 3610,
    5453)), 2, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0143 : BasePool := (.leaf ⟨((6403, -1330, 5054), (-1330,
    7315, 3610), (-5054, -3610,
    5453)), 4, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0144 : BasePool := (.node gPool6p44_pool44Part0142
    gPool6p44_pool44Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0145 : BasePool := (.leaf ⟨((-2015, -2720, -7540),
    (-1760,
    7735, -2320), (7820,
    1040, -2465)), 2, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0146 : BasePool := (.leaf ⟨((-265, 4120, 7160), (5960,
    -4865, 3020), (5720, 5260,
    -2815)), 3, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0147 : BasePool := (.node gPool6p44_pool44Part0145
    gPool6p44_pool44Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0148 : BasePool := (.node gPool6p44_pool44Part0144
    gPool6p44_pool44Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0149 : BasePool := (.leaf ⟨((6051, 5418, 1530), (2682,
    -4749, 6210),
    (4950, -4050, -5235)), 0, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0150 : BasePool := (.leaf ⟨((-1375, 3500, -7360), (6700,
    4735, 1000), (4640,
    -5800, -3625)), 1, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0151 : BasePool := (.node gPool6p44_pool44Part0149
    gPool6p44_pool44Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0152 : BasePool := (.leaf ⟨((-1345, -1240, 8060), (1240,
    -8105, -1040),
    (8060, 1040, 1505)), 1, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0153 : BasePool := (.leaf ⟨((5695, -1960, -5660), (1240,
    -7255, 3760), (-5860,
    -3440, -4705)), 3, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0154 : BasePool := (.node gPool6p44_pool44Part0152
    gPool6p44_pool44Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0155 : BasePool := (.node gPool6p44_pool44Part0151
    gPool6p44_pool44Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0156 : BasePool := (.node gPool6p44_pool44Part0148
    gPool6p44_pool44Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0157 : BasePool := (.node gPool6p44_pool44Part0141
    gPool6p44_pool44Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0158 : BasePool := (.leaf ⟨((5215, 3860, 5120),
    (6380, -2465, -4640), (-640, 6880, -4535)), 4, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0159 : BasePool := (.leaf ⟨((-2815, 1420, -7640),
    (-7540, -2465, 2320), (-1880, 7760, 2135)), 4, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0160 : BasePool := (.node gPool6p44_pool44Part0158
    gPool6p44_pool44Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0161 : BasePool := (.leaf ⟨((-6003, -3654,
    -4350), (1590, 4995, -6390), (5454, -5478, -2925)), 0, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0162 : BasePool := (.leaf ⟨((333, -5706,
    -5970), (-2730, -5715, 5310), (-7794, 1758, -2115)), 0, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0163 : BasePool := (.node gPool6p44_pool44Part0161
    gPool6p44_pool44Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0164 : BasePool := (.node gPool6p44_pool44Part0160
    gPool6p44_pool44Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0165 : BasePool := (.leaf ⟨((2157, -7074, -3690), (-270,
    -3885, 7290), (-7974, -1782, -1245)), 0, 1, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0166 : BasePool := (.leaf ⟨((6909, 4410, 1062), (4230,
    -5565, -4410), (-1638, 4230, -6909)), 0, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0167 : BasePool := (.node gPool6p44_pool44Part0165
    gPool6p44_pool44Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0168 : BasePool := (.leaf ⟨((3555, -3102, -6786), (-2610,
    6525, -4350), (6990, 4014, 1827)), 0, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0169 : BasePool := (.leaf ⟨((4995, 6282, 1974), (-1590,
    3555, -7290), (-6390, 4026, 3357)), 0, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0170 : BasePool := (.node gPool6p44_pool44Part0168
    gPool6p44_pool44Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0171 : BasePool := (.node gPool6p44_pool44Part0167
    gPool6p44_pool44Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0172 : BasePool := (.node gPool6p44_pool44Part0164
    gPool6p44_pool44Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0173 : BasePool := (.leaf ⟨((-2835, -294, -7758), (4230,
    6867, -1806), (6510, -4590, -2205)), 0, 6,
    20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0174 : BasePool := (.leaf ⟨((7265, -2300, 3200), (-2300,
    2975, 7360), (-3200, -7360, 1975)), 3, 0, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0175 : BasePool := (.node gPool6p44_pool44Part0173
    gPool6p44_pool44Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0176 : BasePool := (.leaf ⟨((-6147, 2454, 4950), (-2250,
    -7875, 1110), (5046, -522, 6525)), 0, 1, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0177 : BasePool := (.leaf ⟨((6867, -294, -4590), (-4230,
    2835, -6510), (1806, 7758, 2205)), 0, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0178 : BasePool := (.node gPool6p44_pool44Part0176
    gPool6p44_pool44Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0179 : BasePool := (.node gPool6p44_pool44Part0175
    gPool6p44_pool44Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0180 : BasePool := (.leaf ⟨((5085, -270, -6510), (834,
    -8163, 990), (-6462, -1266, -4995)), 0, 1,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0181 : BasePool := (.leaf ⟨((4131, 3858, -6030), (6642,
    531,
    4890), (2670, -7290, -2835)), 0, 1, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0182 : BasePool := (.node gPool6p44_pool44Part0180
    gPool6p44_pool44Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0183 : BasePool := (.leaf ⟨((6867, -3294, -3210), (-4350,
    -6525, -2610), (-1494, 3858, -7155)), 0,
    1, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0184 : BasePool := (.leaf ⟨((-1341, -5670, 5862), (-5370,
    5085, 3690), (-6138, -3210, -4509)), 0, 2,
    8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0185 : BasePool := (.node gPool6p44_pool44Part0183
    gPool6p44_pool44Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0186 : BasePool := (.node gPool6p44_pool44Part0182
    gPool6p44_pool44Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0187 : BasePool := (.node gPool6p44_pool44Part0179
    gPool6p44_pool44Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0188 : BasePool := (.node gPool6p44_pool44Part0172
    gPool6p44_pool44Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0189 : BasePool := (.node gPool6p44_pool44Part0157
    gPool6p44_pool44Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0190 : BasePool := (.leaf ⟨((6867, 4230, 1806), (-294,
    -2835,
    7758), (4590, -6510, -2205)), 0, 2, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0191 : BasePool := (.leaf ⟨((-3885, 4590, -5670), (4158,
    -3885,
    -5994), (-5994, -5670, -483)), 0, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0192 : BasePool := (.node gPool6p44_pool44Part0190
    gPool6p44_pool44Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0193 : BasePool := (.leaf ⟨((6909, 1638, 4230), (-1062,
    -6909, 4410), (4410, -4230, -5565)), 0, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0194 : BasePool := (.leaf ⟨((-435, 6786, 4698), (3870,
    4323,
    -5886), (-7290, 1890, -3405)), 0, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0195 : BasePool := (.node gPool6p44_pool44Part0193
    gPool6p44_pool44Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0196 : BasePool := (.node gPool6p44_pool44Part0192
    gPool6p44_pool44Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0197 : BasePool := (.leaf ⟨((5085, 3210, -5670),
    (-3690, -4509, -5862), (-5370, 6138, -1341)), 0, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0198 : BasePool := (.leaf ⟨((-1245, -3618, -7326),
    (-6210, 5235, -1530), (5310, 5274, -3507)), 0, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0199 : BasePool := (.node gPool6p44_pool44Part0197
    gPool6p44_pool44Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0200 : BasePool := (.leaf ⟨((45, 4026, -7218),
    (-4410, -6093, -3426), (-6990, 3870, 2115)), 0, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0201 : BasePool := (.leaf ⟨((2925, -3702, 6786),
    (-6390, 2925, 4350), (-4350, -6786, -1827)), 0, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0202 : BasePool := (.node gPool6p44_pool44Part0200
    gPool6p44_pool44Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0203 : BasePool := (.node gPool6p44_pool44Part0199
    gPool6p44_pool44Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0204 : BasePool := (.node gPool6p44_pool44Part0196
    gPool6p44_pool44Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0205 : BasePool := (.leaf ⟨((-1725, 4554, 6678), (4950,
    -4803, 4554), (6390, 4950, -1725)), 0, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0206 : BasePool := (.leaf ⟨((-3319, -7192, 2360), (7400,
    -3625, -640), (1592, 1856, 7895)), 1, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0207 : BasePool := (.node gPool6p44_pool44Part0205
    gPool6p44_pool44Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0208 : BasePool := (.leaf ⟨((1537, -5684, 5800), (-5684,
    3463, 4900), (-5800, -4900, -3265)), 1, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0209 : BasePool := (.leaf ⟨((-319, -7900, 2408), (1508,
    -2425, -7756), (8120, 140, 1535)), 1, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0210 : BasePool := (.node gPool6p44_pool44Part0208
    gPool6p44_pool44Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0211 : BasePool := (.node gPool6p44_pool44Part0207
    gPool6p44_pool44Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0212 : BasePool := (.leaf ⟨((-2111, 3940, 6952), (-3548,
    -6905, 2836), (7160, -2260, 3455)), 1, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0213 : BasePool := (.leaf ⟨((-3167, 3760, -6644), (-5440,
    3935, 4820), (5356, 6220, 967)), 1, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0214 : BasePool := (.node gPool6p44_pool44Part0212
    gPool6p44_pool44Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0215 : BasePool := (.leaf ⟨((3335, -5860, -4780), (7076,
    575, 4232), (-2668, -5800, 5249)), 1, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0216 : BasePool := (.leaf ⟨((-1751, 4768, 6520), (6880,
    -2615, 3760), (4232, 6224, -3415)), 1, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0217 : BasePool := (.node gPool6p44_pool44Part0215
    gPool6p44_pool44Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0218 : BasePool := (.node gPool6p44_pool44Part0214
    gPool6p44_pool44Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0219 : BasePool := (.node gPool6p44_pool44Part0211
    gPool6p44_pool44Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0220 : BasePool := (.node gPool6p44_pool44Part0204
    gPool6p44_pool44Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0221 : BasePool := (.leaf ⟨((545, -3760, 7340), (-4672,
    5921, 3380), (-6796, -4372, -1735)),
    1, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0222 : BasePool := (.leaf ⟨((7937, -1816, -1420), (1784,
    8063, -340), (1460, 20, 8135)), 1, 4, 6,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0223 : BasePool := (.node gPool6p44_pool44Part0221
    gPool6p44_pool44Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0224 : BasePool := (.leaf ⟨((1799, -7732, 2300), (3500,
    -1375, -7360), (7268, 2576, 2975)), 1, 4, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0225 : BasePool := (.leaf ⟨((185, 1820, 8060), (-7228,
    -3871, 1040), (4004, -7072, 1505)), 1, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0226 : BasePool := (.node gPool6p44_pool44Part0224
    gPool6p44_pool44Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0227 : BasePool := (.node gPool6p44_pool44Part0223
    gPool6p44_pool44Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0228 : BasePool := (.leaf ⟨((-6089, -2048, 5200), (-640,
    7895, 2360), (-5552, 1336, -5975)), 1, 4,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0229 : BasePool := (.leaf ⟨((2465, 7424, -2668), (-1040,
    -2465, -7820), (-7820, 2668, 199)), 1, 5, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0230 : BasePool := (.node gPool6p44_pool44Part0228
    gPool6p44_pool44Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0231 : BasePool := (.leaf ⟨((-265, 5720, 5960), (-1000,
    5897, -5704), (-8200, -904, 503)), 1, 5, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0232 : BasePool := (.leaf ⟨((-6185, 1504, 5272), (-160,
    7895, -2440), (-5480, -1928, -5879)), 1, 5, 3,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0233 : BasePool := (.node gPool6p44_pool44Part0231
    gPool6p44_pool44Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0234 : BasePool := (.node gPool6p44_pool44Part0230
    gPool6p44_pool44Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0235 : BasePool := (.node gPool6p44_pool44Part0227
    gPool6p44_pool44Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0236 : BasePool := (.leaf ⟨((-1975, 1856, 7808), (7360,
    3625, 1000), (-3200, 7192,
    -2519)), 1, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0237 : BasePool := (.leaf ⟨((1025, 7112, -4084), (-8200,
    959, -388), (140, 4100, 7175)), 1,
    5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0238 : BasePool := (.node gPool6p44_pool44Part0236
    gPool6p44_pool44Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0239 : BasePool := (.leaf ⟨((2495, -2428, 7496), (-5060,
    -6521, -428), (6040, -4460, -3455)),
    1, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0240 : BasePool := (.leaf ⟨((2465, -6880, 3860), (-2320,
    3233, 7244), (-7540, -3244, -967)), 1, 5,
    18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0241 : BasePool := (.node gPool6p44_pool44Part0239
    gPool6p44_pool44Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0242 : BasePool := (.node gPool6p44_pool44Part0238
    gPool6p44_pool44Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0243 : BasePool := (.leaf ⟨((-545, -7412, 3616), (-340,
    3641, 7412), (-8240, 340,
    -545)), 1, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0244 : BasePool := (.leaf ⟨((-1985, 3100, -7400), (-5860,
    -5767, -844), (-5480, 5044,
    3583)), 1, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0245 : BasePool := (.node gPool6p44_pool44Part0243
    gPool6p44_pool44Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0246 : BasePool := (.leaf ⟨((-3335, 4780, 5860), (-7540,
    -2593, -2176), (580,
    -6224, 5407)), 1, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0247 : BasePool := (.leaf ⟨((-2681, 2692, 7340), (-4900,
    -6625, 640), (6092, -4144,
    3745)), 2, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0248 : BasePool := (.node gPool6p44_pool44Part0246
    gPool6p44_pool44Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0249 : BasePool := (.node gPool6p44_pool44Part0245
    gPool6p44_pool44Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0250 : BasePool := (.node gPool6p44_pool44Part0242
    gPool6p44_pool44Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0251 : BasePool := (.node gPool6p44_pool44Part0235
    gPool6p44_pool44Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0252 : BasePool := (.node gPool6p44_pool44Part0220
    gPool6p44_pool44Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0253 : BasePool := (.node gPool6p44_pool44Part0189
    gPool6p44_pool44Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0254 : BasePool := (.node gPool6p44_pool44Part0126
    gPool6p44_pool44Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0255 : BasePool := (.leaf ⟨((-4729, 1628, 6580), (-4060,
    -7105, -1160), (5428, -3896, 4865)), 2, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0256 : BasePool := (.leaf ⟨((5191, -3812, 5180), (-4060,
    -7105, -1160), (4988, -1816, -6335)), 2, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0257 : BasePool := (.node gPool6p44_pool44Part0255
    gPool6p44_pool44Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0258 : BasePool := (.leaf ⟨((5831, 4508, -3740), (5660,
    -5695, 1960), (-1508, -3944, -7105)), 2, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0259 : BasePool := (.leaf ⟨((5545, 3760, -4840), (4208,
    -7081, -680), (-4456, -2008, -6665)), 2, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0260 : BasePool := (.node gPool6p44_pool44Part0258
    gPool6p44_pool44Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0261 : BasePool := (.node gPool6p44_pool44Part0257
    gPool6p44_pool44Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0262 : BasePool := (.leaf ⟨((-5447, -500, -6196), (-6100,
    2015, 5200), (1196, 8000, -1697)), 2, 2,
    8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0263 : BasePool := (.leaf ⟨((2785, -3140, -7120), (1436,
    -7225, 3748), (-7648, -2500, -1889)), 2, 2, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0264 : BasePool := (.node gPool6p44_pool44Part0262
    gPool6p44_pool44Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0265 : BasePool := (.leaf ⟨((1505, -2140, 7840), (3196,
    -7175, -2572), (7472, 3500, -479)), 2, 2,
    11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0266 : BasePool := (.leaf ⟨((3457, -4376, -6100), (-1576,
    6143, -5300), (7340, 3380, 1735)), 2, 4, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0267 : BasePool := (.node gPool6p44_pool44Part0265
    gPool6p44_pool44Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0268 : BasePool := (.node gPool6p44_pool44Part0264
    gPool6p44_pool44Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0269 : BasePool := (.node gPool6p44_pool44Part0261
    gPool6p44_pool44Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0270 : BasePool := (.leaf ⟨((7895, -160, 2440), (2272,
    3529,
    -7120), (-904, 7472,
    3415)), 2, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0271 : BasePool := (.leaf ⟨((4537, 5884, 3620), (6884,
    -3487, -2960), (-580, 4640,
    -6815)), 2, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0272 : BasePool := (.node gPool6p44_pool44Part0270
    gPool6p44_pool44Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0273 : BasePool := (.leaf ⟨((-3937, 5216, -5060), (-7216,
    -3487, 2020), (-860,
    5380, 6215)), 2, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0274 : BasePool := (.leaf ⟨((-4295, 364, 7052), (-7060,
    -385, -4280), (140, -8248,
    511)), 2, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0275 : BasePool := (.node gPool6p44_pool44Part0273
    gPool6p44_pool44Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0276 : BasePool := (.node gPool6p44_pool44Part0272
    gPool6p44_pool44Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0277 : BasePool := (.leaf ⟨((1535, 2408, 7756), (-8120,
    319,
    1508), (140,
    -7900, 2425)), 2, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0278 : BasePool := (.leaf ⟨((-3265, 1700, -7400), (-7580,
    -263, 3284), (440, 8084,
    1663)), 2, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0279 : BasePool := (.node gPool6p44_pool44Part0277
    gPool6p44_pool44Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0280 : BasePool := (.leaf ⟨((-7865, 2044, 1508), (1540,
    -65,
    8120), (2020, 8008,
    -319)), 2, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0281 : BasePool := (.leaf ⟨((-3625, 5800, 4640), (-3928,
    -5879, 4280), (6304, -328, 5335)),
    3, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0282 : BasePool := (.node gPool6p44_pool44Part0280
    gPool6p44_pool44Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0283 : BasePool := (.node gPool6p44_pool44Part0279
    gPool6p44_pool44Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0284 : BasePool := (.node gPool6p44_pool44Part0276
    gPool6p44_pool44Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0285 : BasePool := (.node gPool6p44_pool44Part0269
    gPool6p44_pool44Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0286 : BasePool := (.leaf ⟨((-4537, 1684, -6700), (1516,
    8063,
    1000), (6740, -680, -4735)), 3, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0287 : BasePool := (.leaf ⟨((1705, 5240, 6160), (1288,
    -6391, 5080),
    (7984, -88, -2135)), 3, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0288 : BasePool := (.node gPool6p44_pool44Part0286
    gPool6p44_pool44Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0289 : BasePool := (.leaf ⟨((1799, 4540, 6668), (-7868,
    2495, 424),
    (-1780, -6440, 4865)), 3, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0290 : BasePool := (.leaf ⟨((3935, 6220, -3760), (6572,
    -4871, -1180),
    (-3104, -2428, -7265)), 3, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0291 : BasePool := (.node gPool6p44_pool44Part0289
    gPool6p44_pool44Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0292 : BasePool := (.node gPool6p44_pool44Part0288
    gPool6p44_pool44Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0293 : BasePool := (.leaf ⟨((-479, 7472, -3500), (7840,
    1505, 2140), (2572, -3196, -7175)), 3, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0294 : BasePool := (.leaf ⟨((-2681, -2692, -7340), (4900,
    -6625, 640), (-6092, -4144, 3745)), 3, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0295 : BasePool := (.node gPool6p44_pool44Part0293
    gPool6p44_pool44Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0296 : BasePool := (.leaf ⟨((-1735, -7340, 3380),
    (6100, -3457, -4376), (5300, 1576, 6143)), 3, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0297 : BasePool := (.leaf ⟨((-7745, -232, -2876), (2360,
    -5249, -5932), (-1660, -6380, 4985)), 3, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0298 : BasePool := (.node gPool6p44_pool44Part0296
    gPool6p44_pool44Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0299 : BasePool := (.node gPool6p44_pool44Part0295
    gPool6p44_pool44Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0300 : BasePool := (.node gPool6p44_pool44Part0292
    gPool6p44_pool44Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0301 : BasePool := (.leaf ⟨((-3935,
    -5440, -4820), (3760, 3167, -6644), (6220, -5356, 967)), 3, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0302 : BasePool := (.leaf ⟨((-3935, 3104,
    -6572), (3760, 7265, 1180), (6220, -2428, -4871)), 3, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0303 : BasePool := (.node gPool6p44_pool44Part0301
    gPool6p44_pool44Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0304 : BasePool := (.leaf ⟨((-2815,
    -776, -7732), (7160, -3455, -2260), (-3020, -7468, 1849)), 3, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0305 : BasePool := (.leaf ⟨((545, 3760,
    -7340), (4672, 5921, 3380), (6796, -4372, -1735)), 4, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0306 : BasePool := (.node gPool6p44_pool44Part0304
    gPool6p44_pool44Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0307 : BasePool := (.node gPool6p44_pool44Part0303
    gPool6p44_pool44Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0308 : BasePool := (.leaf ⟨((-7225, 2500, -3140), (3748,
    1889, -7120), (-1436, -7648, -2785)), 4, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0309 : BasePool := (.leaf ⟨((-127, 7864, -2540), (8264,
    127,
    -20), (20, -2540, -7865)), 4, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0310 : BasePool := (.node gPool6p44_pool44Part0308
    gPool6p44_pool44Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0311 : BasePool := (.leaf ⟨((-503, -904, -8200), (5704,
    5897, -1000), (5960, -5720, 265)), 4, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0312 : BasePool := (.leaf ⟨((385,
    3080, -7660), (7592, 2881, 1540), (3244, -7108, -2695)), 4, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0313 : BasePool := (.node gPool6p44_pool44Part0311
    gPool6p44_pool44Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0314 : BasePool := (.node gPool6p44_pool44Part0310
    gPool6p44_pool44Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0315 : BasePool := (.node gPool6p44_pool44Part0307
    gPool6p44_pool44Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0316 : BasePool := (.node gPool6p44_pool44Part0300
    gPool6p44_pool44Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0317 : BasePool := (.node gPool6p44_pool44Part0285
    gPool6p44_pool44Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0318 : BasePool := (.leaf ⟨((4295, 5860, 3940), (4348,
    1439,
    -6880), (-5564, 5648, -2335)),
    4, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0319 : BasePool := (.leaf ⟨((-5113, -5684, -3140), (3916,
    -5887, 4280), (-5180, 1160, 6335)), 4,
    1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0320 : BasePool := (.node gPool6p44_pool44Part0318
    gPool6p44_pool44Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0321 : BasePool := (.leaf ⟨((-6847, 2500, -3896), (4540,
    4985, -4780), (904, -6100, -5503)),
    4, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0322 : BasePool := (.leaf ⟨((-1567, 7900, -1856), (8060,
    1735, 580), (944, -1700, -8033)), 4, 2,
    19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0323 : BasePool := (.node gPool6p44_pool44Part0321
    gPool6p44_pool44Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0324 : BasePool := (.node gPool6p44_pool44Part0320
    gPool6p44_pool44Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0325 : BasePool := (.leaf ⟨((-3655, 2260, 7060), (1964,
    -7295, 3352), (7148, 3160,
    2689)), 4, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0326 : BasePool := (.leaf ⟨((1343, -1700, -7976), (-7900,
    1735, -1700), (2024, 7900,
    -1343)), 4, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0327 : BasePool := (.node gPool6p44_pool44Part0325
    gPool6p44_pool44Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0328 : BasePool := (.leaf ⟨((3937, 860, -7216), (5060,
    -6215, 2020), (-5216,
    -5380, -3487)), 4, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0329 : BasePool := (.leaf ⟨((2785, -580, 7760), (7780,
    377,
    -2764), (-160, 8236,
    673)), 4, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0330 : BasePool := (.node gPool6p44_pool44Part0328
    gPool6p44_pool44Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0331 : BasePool := (.node gPool6p44_pool44Part0327
    gPool6p44_pool44Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0332 : BasePool := (.node gPool6p44_pool44Part0324
    gPool6p44_pool44Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0333 : BasePool := (.leaf ⟨((2815, -3448, -6964), (1880,
    7489,
    -2948), (7540, -580, 3335)), 4, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0334 : BasePool := (.leaf ⟨((-2335, 3328, -7196), (-7280,
    -3871,
    572), (-3140, 6500, 4025)), 4, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0335 : BasePool := (.node gPool6p44_pool44Part0333
    gPool6p44_pool44Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0336 : BasePool := (.leaf ⟨((-575, 1208, 8156), (8200,
    -769,
    692), (860, 8140, -1145)), 4, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0337 : BasePool := (.leaf ⟨((-3335, -4780, -5860), (7540,
    -2593, -2176),
    (-580, -6224, 5407)), 4, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0338 : BasePool := (.node gPool6p44_pool44Part0336
    gPool6p44_pool44Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0339 : BasePool := (.node gPool6p44_pool44Part0335
    gPool6p44_pool44Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0340 : BasePool := (.leaf ⟨((5335, -640, -6280), (3520,
    7127, 2264), (5240, -4136, 4873)), 4, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0341 : BasePool := (.leaf ⟨((-4579, -6878, -190), (-4750,
    3325,
    -5890), (4978, -3154, -5795)), 3, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0342 : BasePool := (.node gPool6p44_pool44Part0340
    gPool6p44_pool44Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0343 : BasePool := (.leaf ⟨((-1235, 2470, 7790), (6650,
    4883,
    -494), (-4750, 6194, -2717)), 2, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0344 : BasePool := (.leaf ⟨((7895, -160, -2440), (-640,
    -8095,
    -1540), (-2360, 1660, -7745)), 1, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0345 : BasePool := (.node gPool6p44_pool44Part0343
    gPool6p44_pool44Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0346 : BasePool := (.node gPool6p44_pool44Part0342
    gPool6p44_pool44Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0347 : BasePool := (.node gPool6p44_pool44Part0339
    gPool6p44_pool44Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0348 : BasePool := (.node gPool6p44_pool44Part0332
    gPool6p44_pool44Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0349 : BasePool := (.leaf ⟨((7255,
    -3760, 1240), (-3440, -4705, 5860), (-1960, -5660, -5695)), 3, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0350 : BasePool := (.leaf ⟨((5975,
    -5200, -2360), (4400, 2015, 6700), (-3640, -6100, 4225)), 2, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0351 : BasePool := (.node gPool6p44_pool44Part0349
    gPool6p44_pool44Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0352 : BasePool := (.leaf ⟨((343, 8200, 976), (-1160,
    1015,
    -8120), (-8176, 200, 1193)), 1, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0353 : BasePool := (.leaf ⟨((8159,
    -1312, -140), (-1040, -5855, -5740), (812, 5684, -5945)), 2, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0354 : BasePool := (.node gPool6p44_pool44Part0352
    gPool6p44_pool44Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0355 : BasePool := (.node gPool6p44_pool44Part0351
    gPool6p44_pool44Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0356 : BasePool := (.leaf ⟨((-8225, -640, -500), (16,
    -5215,
    6412), (-812, 6380, 5191)), 3, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0357 : BasePool := (.leaf ⟨((7735,
    1760, 2320), (800, 5047, -6496), (-2800, 6304, 4553)), 3, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0358 : BasePool := (.node gPool6p44_pool44Part0356
    gPool6p44_pool44Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0359 : BasePool := (.leaf ⟨((-3625,
    -5800, -4640), (232, -5249, 6380), (-7424, 2668, 2465)), 2, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0360 : BasePool := (.leaf ⟨((-2465, 4640,
    -6380), (7424, 3625, -232), (2668, -5800, -5249)), 3, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0361 : BasePool := (.node gPool6p44_pool44Part0359
    gPool6p44_pool44Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0362 : BasePool := (.node gPool6p44_pool44Part0358
    gPool6p44_pool44Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0363 : BasePool := (.node gPool6p44_pool44Part0355
    gPool6p44_pool44Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0364 : BasePool := (.leaf ⟨((1501, -7790, -2318), (-8018,
    -1805, 874), (-1330, 2090, -7885)), 1, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0365 : BasePool := (.leaf ⟨((-7885, -1330, -2090),
    (-2318,
    1501, 7790), (-874, 8018, -1805)), 2, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0366 : BasePool := (.node gPool6p44_pool44Part0364
    gPool6p44_pool44Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0367 : BasePool := (.leaf ⟨((-8095, -640, -1540), (-160,
    7895, -2440), (1660, -2360, -7745)), 1, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0368 : BasePool := (.leaf ⟨((1015, 1160, -8120), (6680,
    -4865, 140), (-4760, -6580, -1535)), 3, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0369 : BasePool := (.node gPool6p44_pool44Part0367
    gPool6p44_pool44Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0370 : BasePool := (.node gPool6p44_pool44Part0366
    gPool6p44_pool44Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0371 : BasePool := (.leaf ⟨((4031, -5800, 4292), (7192,
    3625, -1856), (-580, 4640, 6815)), 1, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0372 : BasePool := (.leaf ⟨((5945, 140, 5740), (4060,
    -5945,
    -4060), (4060, 5740, -4345)), 2, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0373 : BasePool := (.node gPool6p44_pool44Part0371
    gPool6p44_pool44Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0374 : BasePool := (.leaf ⟨((3935, -7120, -1460), (3760,
    3415, -6520), (6220, 2440, 4865)), 2, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0375 : BasePool := (.leaf ⟨((-8109, -462, 1530), (162,
    -8109, -1590), (1590, -1530, 7965)), 0, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0376 : BasePool := (.node gPool6p44_pool44Part0374
    gPool6p44_pool44Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0377 : BasePool := (.node gPool6p44_pool44Part0373
    gPool6p44_pool44Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0378 : BasePool := (.node gPool6p44_pool44Part0370
    gPool6p44_pool44Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0379 : BasePool := (.node gPool6p44_pool44Part0363
    gPool6p44_pool44Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0380 : BasePool := (.node gPool6p44_pool44Part0348
    gPool6p44_pool44Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0381 : BasePool := (.node gPool6p44_pool44Part0317
    gPool6p44_pool44Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0382 : BasePool := (.leaf ⟨((-4563, -2190, -6534), (6066,
    -4995, -2562),
    (-3270, -6210, 4365)), 0, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0383 : BasePool := (.leaf ⟨((915, -8190, 630), (2898,
    915,
    7686), (-7686,
    -630, 2973)), 0, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0384 : BasePool := (.node gPool6p44_pool44Part0382
    gPool6p44_pool44Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0385 : BasePool := (.leaf ⟨((-3837, -7290, 666), (6966,
    -3405, 2862), (-2250,
    1890, 7725)), 0, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0386 : BasePool := (.leaf ⟨((-5921, 4372, 3760), (3380,
    -1735, 7340), (4672, 6796,
    -545)), 1, 1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0387 : BasePool := (.node gPool6p44_pool44Part0385
    gPool6p44_pool44Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0388 : BasePool := (.node gPool6p44_pool44Part0384
    gPool6p44_pool44Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0389 : BasePool := (.leaf ⟨((4225, 6100, 3640), (2132,
    2951,
    -7420),
    (-6776, 4732, -65)), 1, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0390 : BasePool := (.leaf ⟨((-6215, 5260, 1420), (-2540,
    -4703, 6304), (4820,
    4304, 5153)), 1, 6, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0391 : BasePool := (.node gPool6p44_pool44Part0389
    gPool6p44_pool44Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0392 : BasePool := (.leaf ⟨((3625, -7400, -640), (232,
    -599,
    8240), (-7424,
    -3632, -55)), 2, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0393 : BasePool := (.leaf ⟨((-5887, 116, 5800), (3316,
    -6713, 3500), (4760, 4820,
    4735)), 2, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0394 : BasePool := (.node gPool6p44_pool44Part0392
    gPool6p44_pool44Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0395 : BasePool := (.node gPool6p44_pool44Part0391
    gPool6p44_pool44Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0396 : BasePool := (.node gPool6p44_pool44Part0388
    gPool6p44_pool44Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0397 : BasePool := (.leaf ⟨((-2233, -7844, 1340), (6844,
    -1183,
    4480), (-4060, 2320, 6815)), 3, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0398 : BasePool := (.leaf ⟨((7097, 3196, 2780), (4196,
    -6047, -3760),
    (580, 4640, -6815)), 3, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0399 : BasePool := (.node gPool6p44_pool44Part0397
    gPool6p44_pool44Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0400 : BasePool := (.leaf ⟨((-6521, 4460, 2428), (428,
    -3455, 7496),
    (5060, 6040, 2495)), 3, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0401 : BasePool := (.leaf ⟨((-1415, -8140, 220), (6644,
    -1025, 4808), (-4708,
    1000, 6719)), 3, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0402 : BasePool := (.node gPool6p44_pool44Part0400
    gPool6p44_pool44Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0403 : BasePool := (.node gPool6p44_pool44Part0399
    gPool6p44_pool44Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0404 : BasePool := (.leaf ⟨((4991, 6100, -2488), (1388,
    -4025,
    -7084), (-6440, 3860, -3455)), 3, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0405 : BasePool := (.leaf ⟨((-1235, -2470, -7790),
    (-6650,
    4883,
    -494), (4750, 6194, -2717)), 3, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0406 : BasePool := (.node gPool6p44_pool44Part0404
    gPool6p44_pool44Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0407 : BasePool := (.leaf ⟨((-1485, -4950, -6450),
    (-4050,
    -5235, 4950), (-7050, 4050, -1485)), 0, 0, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0408 : BasePool := (.leaf ⟨((-2015, 2720, -7540), (1760,
    7735, 2320), (7820, -1040, -2465)), 4, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0409 : BasePool := (.node gPool6p44_pool44Part0407
    gPool6p44_pool44Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0410 : BasePool := (.node gPool6p44_pool44Part0406
    gPool6p44_pool44Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0411 : BasePool := (.node gPool6p44_pool44Part0403
    gPool6p44_pool44Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0412 : BasePool := (.node gPool6p44_pool44Part0396
    gPool6p44_pool44Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0413 : BasePool := (.leaf ⟨((4995, -6282, -1974), (1590,
    3555, -7290), (6390, 4026, 3357)), 0, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0414 : BasePool := (.leaf ⟨((5335,
    -2080, -5960), (640, -7585, 3220), (-6280, -2540, -4735)), 3, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0415 : BasePool := (.node gPool6p44_pool44Part0413
    gPool6p44_pool44Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0416 : BasePool := (.leaf ⟨((3335, -6380, -4060), (5060,
    -1415, 6380), (-5620, -5060, 3335)), 3, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0417 : BasePool := (.leaf ⟨((4345, -5740, -4060), (-4060,
    -5945, 4060), (-5740, -140, -5945)), 4, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0418 : BasePool := (.node gPool6p44_pool44Part0416
    gPool6p44_pool44Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0419 : BasePool := (.node gPool6p44_pool44Part0415
    gPool6p44_pool44Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0420 : BasePool := (.leaf ⟨((-7255, -3440, 1960), (-3760,
    4705, -5660), (1240, -5860, -5695)), 4, 0, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0421 : BasePool := (.leaf ⟨((-2335, -7280, -3140),
    (-3760,
    -1865, 7120), (-6980, 3440, -2785)), 4, 0, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0422 : BasePool := (.node gPool6p44_pool44Part0420
    gPool6p44_pool44Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0423 : BasePool := (.leaf ⟨((4365, -5046, -4878), (630,
    6003, -5646), (6990, 2610, 3555)), 0, 5, 6,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0424 : BasePool := (.leaf ⟨((-1485, -7578, 2946), (3210,
    2205, 7290), (-7470, 2454, 2547)), 0, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0425 : BasePool := (.node gPool6p44_pool44Part0423
    gPool6p44_pool44Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0426 : BasePool := (.node gPool6p44_pool44Part0422
    gPool6p44_pool44Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0427 : BasePool := (.node gPool6p44_pool44Part0419
    gPool6p44_pool44Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0428 : BasePool := (.leaf ⟨((-5565, 4230, 4410), (4410,
    6909, -1062), (-4230, 1638, -6909)),
    0, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0429 : BasePool := (.leaf ⟨((-6625, -4900, 640), (-2692,
    2681, -7340), (4144, -6092, -3745)), 2, 4,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0430 : BasePool := (.node gPool6p44_pool44Part0428
    gPool6p44_pool44Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0431 : BasePool := (.leaf ⟨((1025, -1000, 8140), (-5032,
    6401, 1420), (-6476, -5132, 185)), 2, 4,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0432 : BasePool := (.leaf ⟨((385, -1960, 8020), (4280,
    6913,
    1484), (-7060, 4084, 1337)), 3, 5, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0433 : BasePool := (.node gPool6p44_pool44Part0431
    gPool6p44_pool44Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0434 : BasePool := (.node gPool6p44_pool44Part0430
    gPool6p44_pool44Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0435 : BasePool := (.leaf ⟨((991, -6100, -5488), (6412,
    4025, -3316), (5120, -3860, 5215)),
    4, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0436 : BasePool := (.leaf ⟨((-4345, -7028, 196), (5740,
    -3679, -4672), (4060, -2320, 6815)), 4, 5,
    3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0437 : BasePool := (.node gPool6p44_pool44Part0435
    gPool6p44_pool44Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0438 : BasePool := (.leaf ⟨((-5825, 3356, 4808), (860,
    -6215, 5380), (5800, 4292, 4031)), 4, 5,
    19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0439 : BasePool := (.leaf ⟨((-1985, -3100, 7400), (5860,
    -5767, -844), (5480, 5044, 3583)), 4, 6, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0440 : BasePool := (.node gPool6p44_pool44Part0438
    gPool6p44_pool44Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0441 : BasePool := (.node gPool6p44_pool44Part0437
    gPool6p44_pool44Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0442 : BasePool := (.node gPool6p44_pool44Part0434
    gPool6p44_pool44Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0443 : BasePool := (.node gPool6p44_pool44Part0427
    gPool6p44_pool44Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0444 : BasePool := (.node gPool6p44_pool44Part0412
    gPool6p44_pool44Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0445 : BasePool := (.leaf ⟨((1375, -7216, 3788), (4640,
    -2465,
    -6380), (6700, 3188, 3641)), 4, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0446 : BasePool := (.leaf ⟨((-4579, 2470, -6422), (-6422,
    1235, 5054),
    (2470, 7790, 1235)), 4, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0447 : BasePool := (.node gPool6p44_pool44Part0445
    gPool6p44_pool44Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0448 : BasePool := (.leaf ⟨((-3059, 6650, -3838), (7562,
    3325, -266),
    (1330, -3610, -7315)), 4, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0449 : BasePool := (.leaf ⟨((-5795, 190, 5890), (-4978,
    -4579, -4750),
    (3154, -6878, 3325)), 1, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0450 : BasePool := (.node gPool6p44_pool44Part0448
    gPool6p44_pool44Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0451 : BasePool := (.node gPool6p44_pool44Part0447
    gPool6p44_pool44Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0452 : BasePool := (.leaf ⟨((-185, 3380, -7540), (-8060,
    -1735, -580), (-1820, 7340, 3335)), 4, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0453 : BasePool := (.leaf ⟨((867, 3006, 7650), (2610,
    -7395,
    2610), (7794, 2142, -1725)), 0, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0454 : BasePool := (.node gPool6p44_pool44Part0452
    gPool6p44_pool44Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0455 : BasePool := (.leaf ⟨((377, -6364, -5260), (-3364,
    -4927, 5720), (-7540, 1880, -2815)), 1, 1, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0456 : BasePool := (.leaf ⟨((3625, 1000, 7360), (-7192,
    2519,
    3200), (-1856, -7808, 1975)), 1, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0457 : BasePool := (.node gPool6p44_pool44Part0455
    gPool6p44_pool44Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0458 : BasePool := (.node gPool6p44_pool44Part0454
    gPool6p44_pool44Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0459 : BasePool := (.node gPool6p44_pool44Part0451
    gPool6p44_pool44Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0460 : BasePool := (.leaf ⟨((199, -7820,
    2668), (2668, -2465, -7424), (7820, 1040, 2465)), 1, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0461 : BasePool := (.leaf ⟨((6185, -3160, -4480),
    (-5464, -4105, -4648), (-448, 6440, -5161)), 1, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0462 : BasePool := (.node gPool6p44_pool44Part0460
    gPool6p44_pool44Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0463 : BasePool := (.leaf ⟨((6985, 2320,
    3760), (4112, -841, -7120), (-1616, 7888, -1865)), 1, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0464 : BasePool := (.leaf ⟨((71, -1828, 8060),
    (-5860, -5695, -1240), (5828, -5704, -1345)), 1, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0465 : BasePool := (.node gPool6p44_pool44Part0463
    gPool6p44_pool44Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0466 : BasePool := (.node gPool6p44_pool44Part0462
    gPool6p44_pool44Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0467 : BasePool := (.leaf ⟨((-2825,
    -1400, 7640), (-2552, -7511, -2320), (7336, -3152, 2135)), 2, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0468 : BasePool := (.leaf ⟨((-5369,
    5908, -2140), (6100, 4225, -3640), (-1508, -3944, -7105)), 2, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0469 : BasePool := (.node gPool6p44_pool44Part0467
    gPool6p44_pool44Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0470 : BasePool := (.leaf ⟨((-7361, -3752, -220), (280,
    -65,
    -8260), (3748, -7364, 185)), 2, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0471 : BasePool := (.leaf ⟨((4537,
    -5884, -3620), (-6884, -3487, -2960), (580, 4640, -6815)), 3, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0472 : BasePool := (.node gPool6p44_pool44Part0470
    gPool6p44_pool44Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0473 : BasePool := (.node gPool6p44_pool44Part0469
    gPool6p44_pool44Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0474 : BasePool := (.node gPool6p44_pool44Part0466
    gPool6p44_pool44Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0475 : BasePool := (.node gPool6p44_pool44Part0459
    gPool6p44_pool44Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0476 : BasePool := (.leaf ⟨((4985, -3020, -5860), (4108,
    7169, -200), (5156, -2792, 5825)), 3, 1,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0477 : BasePool := (.leaf ⟨((575, -2360, -7900), (2104,
    -7615, 2428), (-7972, -2180, 71)), 3, 3, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0478 : BasePool := (.node gPool6p44_pool44Part0476
    gPool6p44_pool44Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0479 : BasePool := (.leaf ⟨((-5335, 3520, 5240), (-640,
    -7127, 4136), (6280, 2264, 4873)), 3, 6, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0480 : BasePool := (.leaf ⟨((-2881, 1540, -7592), (-7108,
    2695, 3244), (3080, 7660, 385)), 4, 3, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0481 : BasePool := (.node gPool6p44_pool44Part0479
    gPool6p44_pool44Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0482 : BasePool := (.node gPool6p44_pool44Part0478
    gPool6p44_pool44Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0483 : BasePool := (.leaf ⟨((319, -4060, -7192), (-1508,
    -7105, 3944), (-8120, 1160, -1015)), 4, 3,
    14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0484 : BasePool := (.leaf ⟨((-7295, -440, -3860), (-3160,
    -4105, 6440), (-2260, 7160, 3455)), 1, 0, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0485 : BasePool := (.node gPool6p44_pool44Part0483
    gPool6p44_pool44Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0486 : BasePool := (.leaf ⟨((4269, 3042, 6390), (-5058,
    6531, 270), (-4950, -4050, 5235)), 0, 1, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0487 : BasePool := (.leaf ⟨((6335, 3140, -4280), (2180,
    -7615, -2360), (-4840, 680, -6665)), 2, 0, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0488 : BasePool := (.node gPool6p44_pool44Part0486
    gPool6p44_pool44Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0489 : BasePool := (.node gPool6p44_pool44Part0485
    gPool6p44_pool44Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0490 : BasePool := (.node gPool6p44_pool44Part0482
    gPool6p44_pool44Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0491 : BasePool := (.leaf ⟨((-2135, 7640, -2320), (-1880,
    -2815, -7540), (-7760,
    -1420, 2465)), 4, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0492 : BasePool := (.leaf ⟨((45, -1110, -8190), (7722,
    2925,
    -354), (2946, -7650,
    1053)), 0, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0493 : BasePool := (.node gPool6p44_pool44Part0491
    gPool6p44_pool44Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0494 : BasePool := (.leaf ⟨((-3385, 4540, -6020), (3380,
    -4985, -5660), (-6740,
    -4780, 185)), 4, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0495 : BasePool := (.leaf ⟨((4995, 4890, -4410), (4698,
    -6525, -1914), (-4614, -1350,
    -6723)), 0, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0496 : BasePool := (.node gPool6p44_pool44Part0494
    gPool6p44_pool44Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0497 : BasePool := (.node gPool6p44_pool44Part0493
    gPool6p44_pool44Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0498 : BasePool := (.leaf ⟨((1827, -1530, 7914), (1914,
    7965, 1098),
    (-7830, 1590, 2115)), 0, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0499 : BasePool := (.leaf ⟨((-4127, -6236, 3520), (-764,
    4423, 6940),
    (-7120, 3140, -2785)), 1, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0500 : BasePool := (.node gPool6p44_pool44Part0498
    gPool6p44_pool44Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0501 : BasePool := (.leaf ⟨((-8191, -88, 1100), (-440,
    -7295,
    -3860), (1012, -3884, 7225)), 1, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0502 : BasePool := (.leaf ⟨((319, 4840, -6692), (-7192,
    3455, 2156),
    (4060, 5740, 4345)), 1, 3, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0503 : BasePool := (.node gPool6p44_pool44Part0501
    gPool6p44_pool44Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0504 : BasePool := (.node gPool6p44_pool44Part0500
    gPool6p44_pool44Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0505 : BasePool := (.node gPool6p44_pool44Part0497
    gPool6p44_pool44Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0506 : BasePool := (.node gPool6p44_pool44Part0490
    gPool6p44_pool44Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0507 : BasePool := (.node gPool6p44_pool44Part0475
    gPool6p44_pool44Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0508 : BasePool := (.node gPool6p44_pool44Part0444
    gPool6p44_pool44Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0509 : BasePool := (.node gPool6p44_pool44Part0381
    gPool6p44_pool44Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p44_pool44Part0510 : BasePool := (.node gPool6p44_pool44Part0254
    gPool6p44_pool44Part0509)

/-- Generated certificate root. -/
noncomputable def pool44 : BasePool := gPool6p44_pool44Part0510

theorem pool44_ok : poolValid 19 29 dirs19 dirs29 pool44 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
