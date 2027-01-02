/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p17 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool17` for the quad geo pool6p17 case. -/
noncomputable abbrev gPool6p17_pool17Part0000 : BasePool := (.leaf ⟨((3593, 3080, 6776), (-3080,
    7465, -1760), (-6776, -1760, 4393)), 1, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0001 : BasePool := (.leaf ⟨((-6497, -5060, -704), (-220,
    1415,
    -8140), (5104, -6380, -1247)), 1, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0002 : BasePool := (.node gPool6p17_pool17Part0000
    gPool6p17_pool17Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0003 : BasePool := (.leaf ⟨((-7127, 1000, -4064), (4120,
    265,
    -7160), (-736, -8200, -727)), 1, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0004 : BasePool := (.leaf ⟨((-4225, 2360, -6700), (7064,
    575, -4252),
    (-748, -7900, -2311)), 1, 3, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0005 : BasePool := (.node gPool6p17_pool17Part0003
    gPool6p17_pool17Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0006 : BasePool := (.node gPool6p17_pool17Part0002
    gPool6p17_pool17Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0007 : BasePool := (.leaf ⟨((-7511, 2320, -2552), (-3152,
    -2135, 7336), (1400, 7640, 2825)), 1, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0008 : BasePool := (.leaf ⟨((-7423, 1100, 3464), (3380,
    4985,
    5660), (-1336, 6500, -4927)), 1, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0009 : BasePool := (.node gPool6p17_pool17Part0007
    gPool6p17_pool17Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0010 : BasePool := (.leaf ⟨((5695, 5860, 1240), (-4964,
    5575,
    -3548), (-3352, 1700, 7361)), 1, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0011 : BasePool := (.leaf ⟨((-8135, -1460, -20), (-724,
    3935, 7232),
    (-1268, 7120, -4001)), 1, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0012 : BasePool := (.node gPool6p17_pool17Part0010
    gPool6p17_pool17Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0013 : BasePool := (.node gPool6p17_pool17Part0009
    gPool6p17_pool17Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0014 : BasePool := (.node gPool6p17_pool17Part0006
    gPool6p17_pool17Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0015 : BasePool := (.leaf ⟨((5281, 6100, 1792),
    (5708, -5575, 2156), (2800, -140, -7775)), 1, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0016 : BasePool := (.leaf ⟨((7775, 140, -2800), (2324,
    4295, 6668), (1568, -7060, 4001)), 1, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0017 : BasePool := (.node gPool6p17_pool17Part0015
    gPool6p17_pool17Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0018 : BasePool := (.leaf ⟨((-3193, -7540, 1124), (7060,
    -2465, 3520), (-2876, 2320, 7393)), 1, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0019 : BasePool := (.leaf ⟨((6209, 1340, 5288), (1988,
    6905,
    -4084), (-5080, 4340, 4865)), 1, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0020 : BasePool := (.node gPool6p17_pool17Part0018
    gPool6p17_pool17Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0021 : BasePool := (.node gPool6p17_pool17Part0017
    gPool6p17_pool17Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0022 : BasePool := (.leaf ⟨((7511, 80, -3448),
    (-3248, -2615, -7136), (-1160, 7840, -2345)), 1, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0023 : BasePool := (.leaf ⟨((-2233, -1780, -7756),
    (6380, -5215, -640), (-4756, -6160, 2783)), 1, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0024 : BasePool := (.node gPool6p17_pool17Part0022
    gPool6p17_pool17Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0025 : BasePool := (.leaf ⟨((-479, -8240,
    -428), (8128, -545, 1396), (-1420, -340, 8135)), 1, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0026 : BasePool := (.leaf ⟨((-6497, -4400, 2596),
    (-1760, -2015, -7820), (4796, -6700, 647)), 1, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0027 : BasePool := (.node gPool6p17_pool17Part0025
    gPool6p17_pool17Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0028 : BasePool := (.node gPool6p17_pool17Part0024
    gPool6p17_pool17Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0029 : BasePool := (.node gPool6p17_pool17Part0021
    gPool6p17_pool17Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0030 : BasePool := (.node gPool6p17_pool17Part0014
    gPool6p17_pool17Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0031 : BasePool := (.leaf ⟨((3103, 7420, -1904), (4060,
    -3335, -6380), (-6496, 1460, -4897)), 1, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0032 : BasePool := (.leaf ⟨((-6265, -5260, -1180),
    (-2956,
    4865, -5992), (4508, -4120, -5569)), 1, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0033 : BasePool := (.node gPool6p17_pool17Part0031
    gPool6p17_pool17Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0034 : BasePool := (.leaf ⟨((5951, 200, 5732), (-4168,
    5825,
    4124), (-3940, -5860, 4295)), 1, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0035 : BasePool := (.leaf ⟨((-4343, -1880, -6776), (6440,
    2135, -4720), (2824, -7760, 343)), 1, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0036 : BasePool := (.node gPool6p17_pool17Part0034
    gPool6p17_pool17Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0037 : BasePool := (.node gPool6p17_pool17Part0033
    gPool6p17_pool17Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0038 : BasePool := (.leaf ⟨((6049, 4960, 2668), (368,
    -4255,
    7076), (5620, -5060, -3335)), 1, 3,
    19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0039 : BasePool := (.leaf ⟨((-7127, 4120, 736), (-1000,
    -265, -8200), (-4064, -7160, 727)), 1, 3, 19,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0040 : BasePool := (.node gPool6p17_pool17Part0038
    gPool6p17_pool17Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0041 : BasePool := (.leaf ⟨((-5575, 140, -6100), (-4876,
    4865, 4568), (3668, 6680, -3199)), 1, 3,
    19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0042 : BasePool := (.leaf ⟨((-4025, -3140, -6500),
    (-7196,
    2335, 3328), (572, 7280, -3871)), 1, 3, 19,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0043 : BasePool := (.node gPool6p17_pool17Part0041
    gPool6p17_pool17Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0044 : BasePool := (.node gPool6p17_pool17Part0040
    gPool6p17_pool17Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0045 : BasePool := (.node gPool6p17_pool17Part0037
    gPool6p17_pool17Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0046 : BasePool := (.leaf ⟨((4183, 7120, -344), (3760,
    -1865, 7120), (6056, -3760,
    -4183)), 1, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0047 : BasePool := (.leaf ⟨((809, 8000, -1912), (5312,
    -1975, -6016), (-6280, -640,
    -5335)), 1, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0048 : BasePool := (.node gPool6p17_pool17Part0046
    gPool6p17_pool17Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0049 : BasePool := (.leaf ⟨((3881, 7160, -1408), (6392,
    -4105, -3256), (-3520,
    440, -7465)), 1, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0050 : BasePool := (.leaf ⟨((-3671, -7400, -272), (5272,
    -2825, 5704), (-5200, 2360,
    5975)), 1, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0051 : BasePool := (.node gPool6p17_pool17Part0049
    gPool6p17_pool17Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0052 : BasePool := (.node gPool6p17_pool17Part0048
    gPool6p17_pool17Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0053 : BasePool := (.leaf ⟨((1601, 6020, 5432), (7868,
    185,
    -2524),
    (-1960, 5660, -5695)), 1, 3, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0054 : BasePool := (.leaf ⟨((6649, -932, -4820), (4540,
    4255, 5440), (1868,
    -7024, 3935)), 1, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0055 : BasePool := (.node gPool6p17_pool17Part0053
    gPool6p17_pool17Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0056 : BasePool := (.leaf ⟨((-7945, 1160, -1960), (-248,
    -7511, -3440),
    (-2264, -3248, 7255)), 1, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0057 : BasePool := (.leaf ⟨((-3103, -6496, -4060), (1904,
    -4897, 6380),
    (-7420, 1460, 3335)), 1, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0058 : BasePool := (.node gPool6p17_pool17Part0056
    gPool6p17_pool17Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0059 : BasePool := (.node gPool6p17_pool17Part0055
    gPool6p17_pool17Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0060 : BasePool := (.node gPool6p17_pool17Part0052
    gPool6p17_pool17Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0061 : BasePool := (.node gPool6p17_pool17Part0045
    gPool6p17_pool17Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0062 : BasePool := (.node gPool6p17_pool17Part0030
    gPool6p17_pool17Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0063 : BasePool := (.leaf ⟨((-6943,
    4124, 1760), (-2876, -1607, -7580), (-3440, -6980, 2785)), 1, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0064 : BasePool := (.leaf ⟨((4319, 308,
    7040), (-6380, -3335, 4060), (2992, -7556, -1505)), 1, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0065 : BasePool := (.node gPool6p17_pool17Part0063
    gPool6p17_pool17Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0066 : BasePool := (.leaf ⟨((4729,
    6028, 3100), (-1420, -2815, 7640), (6628, -4904, -575)), 1, 4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0067 : BasePool := (.leaf ⟨((-3017,
    -5744, -5120), (6256, -5033, 1960), (-4480, -3160, 6185)), 1, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0068 : BasePool := (.node gPool6p17_pool17Part0066
    gPool6p17_pool17Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0069 : BasePool := (.node gPool6p17_pool17Part0065
    gPool6p17_pool17Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0070 : BasePool := (.leaf ⟨((967, 3244, 7540), (7244,
    3233,
    -2320), (-3860, 6880, -2465)), 1, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0071 : BasePool := (.leaf ⟨((-7721, 2728, 1120), (-1880,
    -2135, -7760), (-2272, -7504, 2615)), 1, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0072 : BasePool := (.node gPool6p17_pool17Part0070
    gPool6p17_pool17Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0073 : BasePool := (.leaf ⟨((3839, -4852, 5480), (-5300,
    2425, 5860), (-5048, -6236, -1985)), 1, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0074 : BasePool := (.leaf ⟨((6337, 4984, -1820), (3416,
    -1663, 7340), (4060, -6380, -3335)), 1, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0075 : BasePool := (.node gPool6p17_pool17Part0073
    gPool6p17_pool17Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0076 : BasePool := (.node gPool6p17_pool17Part0072
    gPool6p17_pool17Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0077 : BasePool := (.node gPool6p17_pool17Part0069
    gPool6p17_pool17Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0078 : BasePool := (.leaf ⟨((-3103, 1904, -7420), (6496,
    4897, -1460), (4060, -6380,
    -3335)), 1, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0079 : BasePool := (.leaf ⟨((4705, 5860, -3440), (-388,
    4409, 6980), (6784, -3812,
    2785)), 1, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0080 : BasePool := (.node gPool6p17_pool17Part0078
    gPool6p17_pool17Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0081 : BasePool := (.leaf ⟨((7105, -3896, -1628), (-1160,
    -4865, 6580), (-4060,
    -5428, -4729)), 1, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0082 : BasePool := (.leaf ⟨((2015, 8000, 500), (4400,
    -673,
    -6964), (-6700, 1964,
    -4423)), 1, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0083 : BasePool := (.node gPool6p17_pool17Part0081
    gPool6p17_pool17Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0084 : BasePool := (.node gPool6p17_pool17Part0080
    gPool6p17_pool17Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0085 : BasePool := (.leaf ⟨((5695, 3352, -4964), (-1240,
    7361, 3548),
    (5860, -1700, 5575)), 1, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0086 : BasePool := (.leaf ⟨((545, -4672, -6796), (3760,
    -5921, 4372), (-7340,
    -3380, 1735)), 1, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0087 : BasePool := (.node gPool6p17_pool17Part0085
    gPool6p17_pool17Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0088 : BasePool := (.leaf ⟨((-2335, -1180, -7840), (3140,
    7367, -2044),
    (7280, -3556, -1633)), 1, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0089 : BasePool := (.leaf ⟨((-2495, 424, -7868), (6440,
    4865, -1780), (4540,
    -6668, -1799)), 1, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0090 : BasePool := (.node gPool6p17_pool17Part0088
    gPool6p17_pool17Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0091 : BasePool := (.node gPool6p17_pool17Part0087
    gPool6p17_pool17Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0092 : BasePool := (.node gPool6p17_pool17Part0084
    gPool6p17_pool17Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0093 : BasePool := (.node gPool6p17_pool17Part0077
    gPool6p17_pool17Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0094 : BasePool := (.leaf ⟨((2465, 6380, 4640),
    (1420, 4423, -6836), (-7760, 2836, 223)), 1, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0095 : BasePool := (.leaf ⟨((-3335, -7340, -1820),
    (6380, -1663, -4984), (4060, -3416, 6337)), 1, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0096 : BasePool := (.node gPool6p17_pool17Part0094
    gPool6p17_pool17Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0097 : BasePool := (.leaf ⟨((6185, -2920,
    4640), (-5480, -3497, 5104), (160, -6896, -4553)), 1, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0098 : BasePool := (.leaf ⟨((7735, -1040,
    -2720), (-2800, -4777, -6136), (-800, 6664, -4823)), 1, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0099 : BasePool := (.node gPool6p17_pool17Part0097
    gPool6p17_pool17Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0100 : BasePool := (.node gPool6p17_pool17Part0096
    gPool6p17_pool17Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0101 : BasePool := (.leaf ⟨((-1015, -7816, -2488),
    (-1160,
    -2345, 7840), (-8120, 1312, -809)), 1, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0102 : BasePool := (.leaf ⟨((7105, -1508, -3944), (2140,
    -5369, 5908), (-3640, -6100, -4225)), 1, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0103 : BasePool := (.node gPool6p17_pool17Part0101
    gPool6p17_pool17Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0104 : BasePool := (.leaf ⟨((2695, -1124, 7732), (1540,
    8095, 640), (-7660, 1232, 2849)), 1, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0105 : BasePool := (.leaf ⟨((-7585, 3188, -784), (3220,
    7609, -212), (640, -500, -8225)), 1, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0106 : BasePool := (.node gPool6p17_pool17Part0104
    gPool6p17_pool17Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0107 : BasePool := (.node gPool6p17_pool17Part0103
    gPool6p17_pool17Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0108 : BasePool := (.node gPool6p17_pool17Part0100
    gPool6p17_pool17Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0109 : BasePool := (.leaf ⟨((7105, -1628, -3896), (-4060,
    -4729, -5428), (-1160, 6580, -4865)), 1, 6, 3,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0110 : BasePool := (.leaf ⟨((-3335, -5684, -4988), (7340,
    -3745, -640), (-1820, -4688, 6559)), 1, 6, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0111 : BasePool := (.node gPool6p17_pool17Part0109
    gPool6p17_pool17Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0112 : BasePool := (.leaf ⟨((-5855, 4276, -3968), (-4460,
    -6905, -860), (-3760, 1532, 7199)), 1, 6,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0113 : BasePool := (.leaf ⟨((4985, 764, 6548), (-5660,
    4705,
    3760), (-3380, -6752, 3361)), 1, 6, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0114 : BasePool := (.node gPool6p17_pool17Part0112
    gPool6p17_pool17Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0115 : BasePool := (.node gPool6p17_pool17Part0111
    gPool6p17_pool17Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0116 : BasePool := (.leaf ⟨((-3625, 4952, -5536), (5800,
    -1961, -5552), (-4640, -6320,
    -2615)), 1, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0117 : BasePool := (.leaf ⟨((-7265, 1180, 3760), (-2300,
    -7673, -2036), (3200, -2836,
    7073)), 1, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0118 : BasePool := (.node gPool6p17_pool17Part0116
    gPool6p17_pool17Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0119 : BasePool := (.leaf ⟨((-6815, -3248, 3364), (4480,
    -6239, 3052), (1340,
    4340, 6905)), 1, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0120 : BasePool := (.leaf ⟨((-3935, 5440, -4820), (-3760,
    3167, 6644), (6220, 5356,
    967)), 1, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0121 : BasePool := (.node gPool6p17_pool17Part0119
    gPool6p17_pool17Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0122 : BasePool := (.node gPool6p17_pool17Part0118
    gPool6p17_pool17Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0123 : BasePool := (.node gPool6p17_pool17Part0115
    gPool6p17_pool17Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0124 : BasePool := (.node gPool6p17_pool17Part0108
    gPool6p17_pool17Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0125 : BasePool := (.node gPool6p17_pool17Part0093
    gPool6p17_pool17Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0126 : BasePool := (.node gPool6p17_pool17Part0062
    gPool6p17_pool17Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0127 : BasePool := (.leaf ⟨((1345, 7192,
    3844), (-1240, 4031, -7108), (-8060, 580, 1735)), 1, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0128 : BasePool := (.leaf ⟨((-4865, 4876, -4568),
    (-140, 5575, 6100), (6680, 3668, -3199)), 1, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0129 : BasePool := (.node gPool6p17_pool17Part0127
    gPool6p17_pool17Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0130 : BasePool := (.leaf ⟨((8135, 860, -1180),
    (-580, 8033, 1856), (1340, -1744, 7967)), 1, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0131 : BasePool := (.leaf ⟨((1985, 5048, 6236), (5480,
    3839, -4852), (-5860, 5300, -2425)), 1, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0132 : BasePool := (.node gPool6p17_pool17Part0130
    gPool6p17_pool17Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0133 : BasePool := (.node gPool6p17_pool17Part0129
    gPool6p17_pool17Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0134 : BasePool := (.leaf ⟨((-6215, 2332,
    4924), (-2020, 5951, -5368), (-5060, -5240, -3905)), 1, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0135 : BasePool := (.leaf ⟨((4705, 6784,
    388), (-3440, 2785, -6980), (-5860, 3812, 4409)), 1, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0136 : BasePool := (.node gPool6p17_pool17Part0134
    gPool6p17_pool17Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0137 : BasePool := (.leaf ⟨((6215, 4652,
    -2836), (-4820, 2689, -6152), (-2540, 6280, 4735)), 1, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0138 : BasePool := (.leaf ⟨((8135, -1420,
    -340), (1460, 7937, 1784), (20, -1816, 8063)), 1, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0139 : BasePool := (.node gPool6p17_pool17Part0137
    gPool6p17_pool17Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0140 : BasePool := (.node gPool6p17_pool17Part0136
    gPool6p17_pool17Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0141 : BasePool := (.node gPool6p17_pool17Part0133
    gPool6p17_pool17Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0142 : BasePool := (.leaf ⟨((-3335, -308, -7556), (6380,
    4319, -2992), (4060, -7040, -1505)), 1, 6, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0143 : BasePool := (.leaf ⟨((8105, -1576, 368), (1240,
    7255,
    3760), (-1040, -3632, 7351)), 1, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0144 : BasePool := (.node gPool6p17_pool17Part0142
    gPool6p17_pool17Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0145 : BasePool := (.leaf ⟨((7105, -1160, -4060), (4168,
    3199, 6380), (676, -7532, 3335)), 2, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0146 : BasePool := (.leaf ⟨((3233,
    4544, 6100), (-5456, -3233, 5300), (5300, -6100, 1735)), 2, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0147 : BasePool := (.node gPool6p17_pool17Part0145
    gPool6p17_pool17Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0148 : BasePool := (.node gPool6p17_pool17Part0144
    gPool6p17_pool17Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0149 : BasePool := (.leaf ⟨((6599, -868, 4900), (1540,
    8095,
    -640), (-4732, 1424, 6625)), 2, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0150 : BasePool := (.leaf ⟨((6719,
    -4708, 1000), (220, -1415, -8140), (4808, 6644, -1025)), 2, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0151 : BasePool := (.node gPool6p17_pool17Part0149
    gPool6p17_pool17Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0152 : BasePool := (.leaf ⟨((4001,
    1568, 7060), (-2800, 7775, -140), (-6668, -2324, 4295)), 2, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0153 : BasePool := (.leaf ⟨((3625, 5800,
    4640), (5288, -5641, 2920), (5216, 1688, -6185)), 2, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0154 : BasePool := (.node gPool6p17_pool17Part0152
    gPool6p17_pool17Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0155 : BasePool := (.node gPool6p17_pool17Part0151
    gPool6p17_pool17Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0156 : BasePool := (.node gPool6p17_pool17Part0148
    gPool6p17_pool17Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0157 : BasePool := (.node gPool6p17_pool17Part0141
    gPool6p17_pool17Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0158 : BasePool := (.leaf ⟨((-2465, -7820, 1040), (-2668,
    -199, -7820), (7424, -2668, -2465)), 2, 1, 4,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0159 : BasePool := (.leaf ⟨((7841, -1312, 2260), (80,
    7265,
    3940), (-2612, -3716, 6905)), 2, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0160 : BasePool := (.node gPool6p17_pool17Part0158
    gPool6p17_pool17Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0161 : BasePool := (.leaf ⟨((4553, -6496, 2320), (3104,
    -553, -7640), (6160, 5080, 2135)), 2, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0162 : BasePool := (.leaf ⟨((-5695, -1960, -5660), (5432,
    1601, -6020), (2524, -7868, 185)), 2, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0163 : BasePool := (.node gPool6p17_pool17Part0161
    gPool6p17_pool17Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0164 : BasePool := (.node gPool6p17_pool17Part0160
    gPool6p17_pool17Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0165 : BasePool := (.leaf ⟨((-449, -932, -8200), (-1180,
    8135, -860), (8168, 1124, -575)), 2, 1,
    14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0166 : BasePool := (.leaf ⟨((8095, 160, -1660), (-848,
    -6689, -4780), (-1436, 4852, -6535)), 2, 1, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0167 : BasePool := (.node gPool6p17_pool17Part0165
    gPool6p17_pool17Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0168 : BasePool := (.leaf ⟨((-8135, 1420, -340), (428,
    479,
    -8240), (-1396, -8128, -545)), 2, 1, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0169 : BasePool := (.leaf ⟨((1601, 7868, 1960), (-6020,
    -185, 5660), (5432, -2524, 5695)), 2, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0170 : BasePool := (.node gPool6p17_pool17Part0168
    gPool6p17_pool17Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0171 : BasePool := (.node gPool6p17_pool17Part0167
    gPool6p17_pool17Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0172 : BasePool := (.node gPool6p17_pool17Part0164
    gPool6p17_pool17Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0173 : BasePool := (.leaf ⟨((-7687, -316, -3020), (2684,
    3137, -7160), (1420, -7640,
    -2815)), 2, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0174 : BasePool := (.leaf ⟨((-6185, 2920, 4640), (1688,
    -5641, 5800), (5216, 5288,
    3625)), 2, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0175 : BasePool := (.node gPool6p17_pool17Part0173
    gPool6p17_pool17Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0176 : BasePool := (.leaf ⟨((8063, -1816, -20), (-1784,
    -7937, 1460), (-340, -1420,
    -8135)), 2, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0177 : BasePool := (.leaf ⟨((4409, 3812, 5860), (6980,
    -2785, -3440), (388, 6784,
    -4705)), 2, 1, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0178 : BasePool := (.node gPool6p17_pool17Part0176
    gPool6p17_pool17Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0179 : BasePool := (.node gPool6p17_pool17Part0175
    gPool6p17_pool17Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0180 : BasePool := (.leaf ⟨((-8071, 1172, -1340), (-1780,
    -5215, 6160),
    (28, 6304, 5345)), 2, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0181 : BasePool := (.leaf ⟨((-2183, -7844, -1420), (7556,
    -1567, -2960), (2540,
    -2080, 7585)), 2, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0182 : BasePool := (.node gPool6p17_pool17Part0180
    gPool6p17_pool17Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0183 : BasePool := (.leaf ⟨((7255, 1240, -3760), (3928,
    -1271, 7160), (496,
    -8072, -1705)), 2, 1, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0184 : BasePool := (.leaf ⟨((-1985, 1960, -7780), (7976,
    -385, -2132), (-868,
    -8020, -1799)), 2, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0185 : BasePool := (.node gPool6p17_pool17Part0183
    gPool6p17_pool17Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0186 : BasePool := (.node gPool6p17_pool17Part0182
    gPool6p17_pool17Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0187 : BasePool := (.node gPool6p17_pool17Part0179
    gPool6p17_pool17Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0188 : BasePool := (.node gPool6p17_pool17Part0172
    gPool6p17_pool17Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0189 : BasePool := (.node gPool6p17_pool17Part0157
    gPool6p17_pool17Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0190 : BasePool := (.leaf ⟨((-5215, 3860,
    -5120), (3316, -4025, -6412), (-5488, -6100, 991)), 2, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0191 : BasePool := (.leaf ⟨((4729, 1660, 6572),
    (1028, 7745, -2696), (-6700, 2360, 4225)), 2, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0192 : BasePool := (.node gPool6p17_pool17Part0190
    gPool6p17_pool17Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0193 : BasePool := (.leaf ⟨((-1271, -8120, 872),
    (7928, -1015, 2104), (-1960, 1160, 7945)), 2, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0194 : BasePool := (.leaf ⟨((-6017, -3080, -4756), (5240,
    -385, -6380), (2156, -7660, 2233)), 2, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0195 : BasePool := (.node gPool6p17_pool17Part0193
    gPool6p17_pool17Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0196 : BasePool := (.node gPool6p17_pool17Part0192
    gPool6p17_pool17Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0197 : BasePool := (.leaf ⟨((-3233, -5300,
    5456), (6100, 1735, 5300), (-4544, 6100, 3233)), 2, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0198 : BasePool := (.leaf ⟨((-7423, 1100, -3464),
    (3380, 4985, -5660), (1336, -6500, -4927)), 2, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0199 : BasePool := (.node gPool6p17_pool17Part0197
    gPool6p17_pool17Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0200 : BasePool := (.leaf ⟨((97, -6500, -5104),
    (-1660, 4985, -6380), (8096, 1100, -1247)), 2, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0201 : BasePool := (.leaf ⟨((-2815, -5260, -5720),
    (-3916, 6215, -3788), (6712, 1420, -4609)), 2, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0202 : BasePool := (.node gPool6p17_pool17Part0200
    gPool6p17_pool17Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0203 : BasePool := (.node gPool6p17_pool17Part0199
    gPool6p17_pool17Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0204 : BasePool := (.node gPool6p17_pool17Part0196
    gPool6p17_pool17Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0205 : BasePool := (.leaf ⟨((-2695, -7660, 1540), (-3244,
    -385, -7592), (7108, -3080, -2881)), 2, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0206 : BasePool := (.leaf ⟨((-4345, -1540, -6860), (2884,
    -7745, -88), (-6412, -2440, 4609)), 2, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0207 : BasePool := (.node gPool6p17_pool17Part0205
    gPool6p17_pool17Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0208 : BasePool := (.leaf ⟨((8057, 1460, -1124), (-1780,
    4865, -6440), (-476, 6520, 5057)), 2, 2, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0209 : BasePool := (.leaf ⟨((5695, 1960, 5660), (3944,
    -7105, -1508), (4508, 3740, -5831)), 2, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0210 : BasePool := (.node gPool6p17_pool17Part0208
    gPool6p17_pool17Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0211 : BasePool := (.node gPool6p17_pool17Part0207
    gPool6p17_pool17Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0212 : BasePool := (.leaf ⟨((3881, 7160, 1408), (6392,
    -4105, 3256), (3520, -440, -7465)), 2, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0213 : BasePool := (.leaf ⟨((3935, 6740, -2720), (7244,
    -3385, 2092), (592, -3380, -7519)), 2, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0214 : BasePool := (.node gPool6p17_pool17Part0212
    gPool6p17_pool17Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0215 : BasePool := (.leaf ⟨((-97, -7120, -4196), (2720,
    3935, -6740), (7804, -1460, 2297)), 2, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0216 : BasePool := (.leaf ⟨((-7337, 2320, -3016), (3760,
    3415, -6520), (-584, -7160, -4087)), 2, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0217 : BasePool := (.node gPool6p17_pool17Part0215
    gPool6p17_pool17Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0218 : BasePool := (.node gPool6p17_pool17Part0214
    gPool6p17_pool17Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0219 : BasePool := (.node gPool6p17_pool17Part0211
    gPool6p17_pool17Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0220 : BasePool := (.node gPool6p17_pool17Part0204
    gPool6p17_pool17Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0221 : BasePool := (.leaf ⟨((-2785, 3440, -6980), (6784,
    4705, -388), (3812, -5860,
    -4409)), 2, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0222 : BasePool := (.leaf ⟨((8135, 860, 1180), (-1124,
    -575,
    8168), (932, -8200, -449)),
    2, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0223 : BasePool := (.node gPool6p17_pool17Part0221
    gPool6p17_pool17Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0224 : BasePool := (.leaf ⟨((-3625, -640, -7400), (1856,
    7895, -1592), (7192, -2360,
    -3319)), 2, 2, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0225 : BasePool := (.leaf ⟨((1543, 7780, 2324), (7900,
    -1985, 1400), (1876, 1960,
    -7807)), 2, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0226 : BasePool := (.node gPool6p17_pool17Part0224
    gPool6p17_pool17Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0227 : BasePool := (.node gPool6p17_pool17Part0223
    gPool6p17_pool17Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0228 : BasePool := (.leaf ⟨((3455, 7160, 2260), (-776,
    2815,
    -7732),
    (-7468, 3020, 1849)), 2, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0229 : BasePool := (.leaf ⟨((-1567, -2080, -7844),
    (-2960,
    7585, -1420),
    (7556, 2540, -2183)), 2, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0230 : BasePool := (.node gPool6p17_pool17Part0228
    gPool6p17_pool17Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0231 : BasePool := (.leaf ⟨((4543, 5080, 4676), (4840,
    -6335, 2180),
    (4924, 1540, -6457)), 2, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0232 : BasePool := (.leaf ⟨((1975, 640, 8000), (6784,
    -4535,
    -1312), (4288,
    6880, -1609)), 2, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0233 : BasePool := (.node gPool6p17_pool17Part0231
    gPool6p17_pool17Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0234 : BasePool := (.node gPool6p17_pool17Part0230
    gPool6p17_pool17Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0235 : BasePool := (.node gPool6p17_pool17Part0227
    gPool6p17_pool17Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0236 : BasePool := (.leaf ⟨((4423, -3140, 6236), (6940,
    2785, -3520), (-764, 7120, 4127)), 2, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0237 : BasePool := (.leaf ⟨((-2135, -7640, -2320), (7336,
    -2825,
    2552), (-3152, -1400, 7511)), 2, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0238 : BasePool := (.node gPool6p17_pool17Part0236
    gPool6p17_pool17Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0239 : BasePool := (.leaf ⟨((2495, 6440, 4540), (-424,
    4865,
    -6668), (-7868, 1780, 1799)), 2, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0240 : BasePool := (.leaf ⟨((-4735, 4760, -4820), (4984,
    -1535,
    -6412), (-4588, -6580, -1991)), 2, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0241 : BasePool := (.node gPool6p17_pool17Part0239
    gPool6p17_pool17Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0242 : BasePool := (.node gPool6p17_pool17Part0238
    gPool6p17_pool17Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0243 : BasePool := (.leaf ⟨((343, 4720, 6776),
    (-7760, -2135, 1880), (2824, -6440, 4343)), 2, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0244 : BasePool := (.leaf ⟨((7105, 3640, -2140),
    (-3944, 4225, -5908), (-1508, 6100, 5369)), 2, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0245 : BasePool := (.node gPool6p17_pool17Part0243
    gPool6p17_pool17Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0246 : BasePool := (.leaf ⟨((-6919, -340,
    -4508), (3892, 3745, -6256), (2300, -7360, -2975)), 2, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0247 : BasePool := (.leaf ⟨((2785, 4540,
    6320), (-6556, 4985, -692), (-4192, -4780, 5281)), 2, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0248 : BasePool := (.node gPool6p17_pool17Part0246
    gPool6p17_pool17Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0249 : BasePool := (.node gPool6p17_pool17Part0245
    gPool6p17_pool17Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0250 : BasePool := (.node gPool6p17_pool17Part0242
    gPool6p17_pool17Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0251 : BasePool := (.node gPool6p17_pool17Part0235
    gPool6p17_pool17Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0252 : BasePool := (.node gPool6p17_pool17Part0220
    gPool6p17_pool17Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0253 : BasePool := (.node gPool6p17_pool17Part0189
    gPool6p17_pool17Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0254 : BasePool := (.node gPool6p17_pool17Part0126
    gPool6p17_pool17Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0255 : BasePool := (.leaf ⟨((-5855, -4460, -3760),
    (-4276,
    6905, -1532), (3968, 860,
    -7199)), 2, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0256 : BasePool := (.leaf ⟨((-8135, -20, 1460), (-1268,
    -4001, -7120), (724, -7232,
    3935)), 2, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0257 : BasePool := (.node gPool6p17_pool17Part0255
    gPool6p17_pool17Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0258 : BasePool := (.leaf ⟨((-5335, -3520, -5240),
    (-6208,
    4169, 3520), (1144,
    6208, -5335)), 2, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0259 : BasePool := (.leaf ⟨((7351, -368, -3760), (1040,
    8105, 1240), (3632, -1576,
    7255)), 2, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0260 : BasePool := (.node gPool6p17_pool17Part0258
    gPool6p17_pool17Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0261 : BasePool := (.node gPool6p17_pool17Part0257
    gPool6p17_pool17Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0262 : BasePool := (.leaf ⟨((-4553, 6304, -2800), (-6496,
    -5047, -800),
    (-2320, 1760, 7735)), 2, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0263 : BasePool := (.leaf ⟨((-5761, -3052, 5080), (4820,
    -6535, 1540), (3448,
    4036, 6335)), 2, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0264 : BasePool := (.node gPool6p17_pool17Part0262
    gPool6p17_pool17Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0265 : BasePool := (.leaf ⟨((7775, -2800, -140), (1568,
    4001, 7060), (-2324,
    -6668, 4295)), 2, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0266 : BasePool := (.leaf ⟨((8057, 1124, -1460), (476,
    5057,
    6520), (1780, -6440,
    4865)), 2, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0267 : BasePool := (.node gPool6p17_pool17Part0265
    gPool6p17_pool17Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0268 : BasePool := (.node gPool6p17_pool17Part0264
    gPool6p17_pool17Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0269 : BasePool := (.node gPool6p17_pool17Part0261
    gPool6p17_pool17Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0270 : BasePool := (.leaf ⟨((4871, 6572, 1180), (-6220,
    3935,
    3760), (2428, -3104, 7265)), 2, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0271 : BasePool := (.leaf ⟨((3079, 6628, 3860), (-7580,
    3265, 440),
    (-1172, -3704, 7295)), 2, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0272 : BasePool := (.node gPool6p17_pool17Part0270
    gPool6p17_pool17Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0273 : BasePool := (.leaf ⟨((6049, -5132, -2320), (20,
    -3385,
    7540), (-5632, -5524, -2465)), 2, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0274 : BasePool := (.leaf ⟨((4777, 6664, 1040), (-6136,
    4823,
    -2720), (-2800, 800, 7735)), 2, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0275 : BasePool := (.node gPool6p17_pool17Part0273
    gPool6p17_pool17Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0276 : BasePool := (.node gPool6p17_pool17Part0272
    gPool6p17_pool17Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0277 : BasePool := (.leaf ⟨((-7871, 2428, 680), (2500,
    7225, 3140), (328, 3196, -7615)), 2, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0278 : BasePool := (.leaf ⟨((1633, 3556, 7280), (-2044,
    7367,
    -3140), (-7840, -1180, 2335)), 2, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0279 : BasePool := (.node gPool6p17_pool17Part0277
    gPool6p17_pool17Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0280 : BasePool := (.leaf ⟨((2951, 2132, 7420), (6100,
    4225, -3640), (-4732, 6776, -65)), 2, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0281 : BasePool := (.leaf ⟨((-5345, 6160, 1340), (-1792,
    -3169,
    7420), (6044, 4508, 3385)), 2, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0282 : BasePool := (.node gPool6p17_pool17Part0280
    gPool6p17_pool17Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0283 : BasePool := (.node gPool6p17_pool17Part0279
    gPool6p17_pool17Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0284 : BasePool := (.node gPool6p17_pool17Part0276
    gPool6p17_pool17Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0285 : BasePool := (.node gPool6p17_pool17Part0269
    gPool6p17_pool17Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0286 : BasePool := (.leaf ⟨((377,
    -7636, -3140), (-8236, -127, -680), (580, 3160, -7615)), 2, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0287 : BasePool := (.leaf ⟨((-7393, 1124,
    3520), (2876, -3193, 7060), (2320, 7540, 2465)), 2, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0288 : BasePool := (.node gPool6p17_pool17Part0286
    gPool6p17_pool17Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0289 : BasePool := (.leaf ⟨((-503, 5704,
    5960), (904, -5897, 5720), (8200, 1000, -265)), 2, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0290 : BasePool := (.leaf ⟨((7199, 3968, -860),
    (3760, -5855, 4460), (1532, -4276, -6905)), 2, 4, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0291 : BasePool := (.node gPool6p17_pool17Part0289
    gPool6p17_pool17Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0292 : BasePool := (.node gPool6p17_pool17Part0288
    gPool6p17_pool17Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0293 : BasePool := (.leaf ⟨((-3655,
    -7060, 2260), (-7148, 2689, -3160), (1964, -3352, -7295)), 2, 4, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0294 : BasePool := (.leaf ⟨((-4225,
    -748, -7064), (6700, 2311, -4252), (2360, -7900, -575)), 2, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0295 : BasePool := (.node gPool6p17_pool17Part0293
    gPool6p17_pool17Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0296 : BasePool := (.leaf ⟨((-3625, -6304, 3928), (-4640,
    5335, 4280), (-5800, -328, -5879)), 2, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0297 : BasePool := (.leaf ⟨((-1505, -4004, -7072),
    (-8060,
    -185, 1820), (-1040, 7228, -3871)), 2, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0298 : BasePool := (.node gPool6p17_pool17Part0296
    gPool6p17_pool17Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0299 : BasePool := (.node gPool6p17_pool17Part0295
    gPool6p17_pool17Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0300 : BasePool := (.node gPool6p17_pool17Part0292
    gPool6p17_pool17Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0301 : BasePool := (.leaf ⟨((6985, 4336, 848), (-2960,
    3415,
    6920), (3280, -6152, 4439)), 2, 5, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0302 : BasePool := (.leaf ⟨((-7615, 2180, -2360), (-1340,
    -7673, -2764), (-2920, -2164, 7423)), 2, 5, 4,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0303 : BasePool := (.node gPool6p17_pool17Part0301
    gPool6p17_pool17Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0304 : BasePool := (.leaf ⟨((5575, -5708, 2156), (-6100,
    -5281, 1792), (140, -2800, -7775)), 2, 5,
    7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0305 : BasePool := (.leaf ⟨((-7945, 2264, -248), (1960,
    7255, 3440), (1160, 3248, -7511)), 2, 5, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0306 : BasePool := (.node gPool6p17_pool17Part0304
    gPool6p17_pool17Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0307 : BasePool := (.node gPool6p17_pool17Part0303
    gPool6p17_pool17Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0308 : BasePool := (.leaf ⟨((2135, 3152, 7336), (-2320,
    7511, -2552), (-7640, -1400, 2825)),
    2, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0309 : BasePool := (.leaf ⟨((-4535, 1312, -6784), (-6880,
    -1609, 4288), (-640, 8000, 1975)), 2, 5,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0310 : BasePool := (.node gPool6p17_pool17Part0308
    gPool6p17_pool17Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0311 : BasePool := (.leaf ⟨((-1735, -6100, -5300), (5300,
    3233, -5456), (6100, -4544, 3233)), 2,
    5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0312 : BasePool := (.leaf ⟨((-5575, 4964, -3548), (-5860,
    -5695, 1240), (-1700, 3352, 7361)), 2, 5,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0313 : BasePool := (.node gPool6p17_pool17Part0311
    gPool6p17_pool17Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0314 : BasePool := (.node gPool6p17_pool17Part0310
    gPool6p17_pool17Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0315 : BasePool := (.node gPool6p17_pool17Part0307
    gPool6p17_pool17Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0316 : BasePool := (.node gPool6p17_pool17Part0300
    gPool6p17_pool17Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0317 : BasePool := (.node gPool6p17_pool17Part0285
    gPool6p17_pool17Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0318 : BasePool := (.leaf ⟨((-3335, -7076, -2668), (5060,
    -4255,
    4960), (-5620, 368, 6049)), 2, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0319 : BasePool := (.leaf ⟨((4735, 3220, 5960), (3500,
    5063,
    -5516),
    (-5800, 5684, 1537)), 2, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0320 : BasePool := (.node gPool6p17_pool17Part0318
    gPool6p17_pool17Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0321 : BasePool := (.leaf ⟨((6815, 2960, -3620), (-4640,
    3487,
    -5884), (-580, 6884, 4537)), 2, 5, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0322 : BasePool := (.leaf ⟨((-2465, 2320, -7540), (-6880,
    3233,
    3244), (3860, 7244, 967)), 2, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0323 : BasePool := (.node gPool6p17_pool17Part0321
    gPool6p17_pool17Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0324 : BasePool := (.node gPool6p17_pool17Part0320
    gPool6p17_pool17Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0325 : BasePool := (.leaf ⟨((575, -6628, -4904),
    (-3100, -4729, 6028), (-7640, 1420, -2815)), 2, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0326 : BasePool := (.leaf ⟨((-7295, 88, 3884), (-440,
    8191, -1012), (-3860, -1100, -7225)), 2, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0327 : BasePool := (.node gPool6p17_pool17Part0325
    gPool6p17_pool17Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0328 : BasePool := (.leaf ⟨((2465, 5792, 5356),
    (2320, 4831, -6292), (-7540, 3380, -185)), 2, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0329 : BasePool := (.leaf ⟨((6815, -4480, -1340),
    (-2320, -1183, -7844), (4060, 6844, -2233)), 2, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0330 : BasePool := (.node gPool6p17_pool17Part0328
    gPool6p17_pool17Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0331 : BasePool := (.node gPool6p17_pool17Part0327
    gPool6p17_pool17Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0332 : BasePool := (.node gPool6p17_pool17Part0324
    gPool6p17_pool17Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0333 : BasePool := (.leaf ⟨((-1495, 1568, -7976), (-4960,
    -6601, -368), (-6440, 4720, 2135)), 2, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0334 : BasePool := (.leaf ⟨((2815, 6028, 4904), (-1420,
    -4729, 6628), (7640, -3100, -575)), 2, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0335 : BasePool := (.node gPool6p17_pool17Part0333
    gPool6p17_pool17Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0336 : BasePool := (.leaf ⟨((3905, 3224, 6532), (-5240,
    -3905, 5060), (5060, -6532, 199)), 2, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0337 : BasePool := (.leaf ⟨((-2615, 2272, -7504), (-1120,
    7721, 2728), (7760, 1880, -2135)), 2, 5, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0338 : BasePool := (.node gPool6p17_pool17Part0336
    gPool6p17_pool17Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0339 : BasePool := (.node gPool6p17_pool17Part0335
    gPool6p17_pool17Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0340 : BasePool := (.leaf ⟨((2465, 3860, 6880), (-7540,
    -967, 3244), (2320, -7244, 3233)), 2, 5, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0341 : BasePool := (.leaf ⟨((2465, 7424, 2668), (7760,
    -2785, 580), (1420, 2332, -7801)), 2, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0342 : BasePool := (.node gPool6p17_pool17Part0340
    gPool6p17_pool17Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0343 : BasePool := (.leaf ⟨((7585, -2960, -1420), (-2080,
    -1567, -7844), (2540, 7556, -2183)), 2, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0344 : BasePool := (.leaf ⟨((55, -8144, -1408), (8240,
    -55,
    640), (-640, -1408, 8119)), 2, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0345 : BasePool := (.node gPool6p17_pool17Part0343
    gPool6p17_pool17Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0346 : BasePool := (.node gPool6p17_pool17Part0342
    gPool6p17_pool17Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0347 : BasePool := (.node gPool6p17_pool17Part0339
    gPool6p17_pool17Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0348 : BasePool := (.node gPool6p17_pool17Part0332
    gPool6p17_pool17Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0349 : BasePool := (.leaf ⟨((-3455, 2488, -7084), (-6440,
    -4991, 1388), (-3860, 6100,
    4025)), 2, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0350 : BasePool := (.leaf ⟨((-6215, -5060, -2020), (-860,
    3937, -7216), (5380, -5216,
    -3487)), 2, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0351 : BasePool := (.node gPool6p17_pool17Part0349
    gPool6p17_pool17Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0352 : BasePool := (.leaf ⟨((-2425, -724, -7868), (140,
    8225, -800), (7900, -368,
    -2401)), 2, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0353 : BasePool := (.leaf ⟨((6985, -4112, 1616), (2320,
    841,
    -7888), (3760, 7120, 1865)),
    2, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0354 : BasePool := (.node gPool6p17_pool17Part0352
    gPool6p17_pool17Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0355 : BasePool := (.node gPool6p17_pool17Part0351
    gPool6p17_pool17Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0356 : BasePool := (.leaf ⟨((-3265, -5800, 4900), (5800,
    1537, 5684), (-4900,
    5684, 3463)), 2, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0357 : BasePool := (.leaf ⟨((-1495, -2176, -7832), (5440,
    -6185, 680), (-6040, -5032,
    2551)), 2, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0358 : BasePool := (.node gPool6p17_pool17Part0356
    gPool6p17_pool17Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0359 : BasePool := (.leaf ⟨((5975, 272, 5704), (-5200,
    3671,
    5272), (-2360, -7400,
    2825)), 2, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0360 : BasePool := (.leaf ⟨((8135, -340, 1420), (20,
    8063,
    1816), (-1460, -1784, 7937)),
    2, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0361 : BasePool := (.node gPool6p17_pool17Part0359
    gPool6p17_pool17Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0362 : BasePool := (.node gPool6p17_pool17Part0358
    gPool6p17_pool17Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0363 : BasePool := (.node gPool6p17_pool17Part0355
    gPool6p17_pool17Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0364 : BasePool := (.leaf ⟨((-7865, -2020, 1540), (1508,
    319, 8120),
    (-2044, 8008, 65)), 3, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0365 : BasePool := (.leaf ⟨((-4159, -3812, -6040),
    (-6940,
    505, 4460), (-1688,
    7316, -3455)), 3, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0366 : BasePool := (.node gPool6p17_pool17Part0364
    gPool6p17_pool17Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0367 : BasePool := (.leaf ⟨((3809, 7312, -580), (-2720,
    2015, 7540), (6812,
    -3284, 3335)), 3, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0368 : BasePool := (.leaf ⟨((-6601, -1568, -4720), (4960,
    -1495, -6440), (368, -7976,
    2135)), 3, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0369 : BasePool := (.node gPool6p17_pool17Part0367
    gPool6p17_pool17Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0370 : BasePool := (.node gPool6p17_pool17Part0366
    gPool6p17_pool17Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0371 : BasePool := (.leaf ⟨((-5641, -5288, -2920),
    (-5800,
    3625, 4640),
    (-1688, 5216, -6185)), 3, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0372 : BasePool := (.leaf ⟨((-7489, 3448, -580), (-1880,
    -2815, 7540),
    (2948, 6964, 3335)), 3, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0373 : BasePool := (.node gPool6p17_pool17Part0371
    gPool6p17_pool17Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0374 : BasePool := (.leaf ⟨((-5473, -5564, 2720), (3364,
    377, 7540),
    (-5200, 6100, 2015)), 3, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0375 : BasePool := (.leaf ⟨((-4703, 5996, -3200), (-6796,
    -4103, 2300), (80,
    3940, 7265)), 3, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0376 : BasePool := (.node gPool6p17_pool17Part0374
    gPool6p17_pool17Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0377 : BasePool := (.node gPool6p17_pool17Part0373
    gPool6p17_pool17Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0378 : BasePool := (.node gPool6p17_pool17Part0370
    gPool6p17_pool17Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0379 : BasePool := (.node gPool6p17_pool17Part0363
    gPool6p17_pool17Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0380 : BasePool := (.node gPool6p17_pool17Part0348
    gPool6p17_pool17Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0381 : BasePool := (.node gPool6p17_pool17Part0317
    gPool6p17_pool17Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0382 : BasePool := (.leaf ⟨((-6337,
    4984, 1820), (3416, 1663, 7340), (4060, 6380, -3335)), 3, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0383 : BasePool := (.leaf ⟨((3103, 1904,
    7420), (6496, -4897, -1460), (4060, 6380, -3335)), 3, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0384 : BasePool := (.node gPool6p17_pool17Part0382
    gPool6p17_pool17Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0385 : BasePool := (.leaf ⟨((1375,
    -400, 8140), (2848, -7711, -860), (7636, 2948, -1145)), 3, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0386 : BasePool := (.leaf ⟨((-5951, -5368,
    2020), (5240, -3905, 5060), (-2332, 4924, 6215)), 3, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0387 : BasePool := (.node gPool6p17_pool17Part0385
    gPool6p17_pool17Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0388 : BasePool := (.node gPool6p17_pool17Part0384
    gPool6p17_pool17Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0389 : BasePool := (.leaf ⟨((4319, 2992, 6380), (7040,
    -1505, -4060), (-308, 7556, -3335)), 3, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0390 : BasePool := (.leaf ⟨((7841, -2612, 80), (2260,
    6905,
    3940), (-1312, -3716, 7265)), 3, 1, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0391 : BasePool := (.node gPool6p17_pool17Part0389
    gPool6p17_pool17Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0392 : BasePool := (.leaf ⟨((-1975, -3200, -7360),
    (-3968,
    -6199, 3760), (-6976, 4432, -55)), 3, 1, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0393 : BasePool := (.leaf ⟨((-6359, 3080, 4288), (1288,
    7415, -3416), (-5120, -1960, -6185)), 3, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0394 : BasePool := (.node gPool6p17_pool17Part0392
    gPool6p17_pool17Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0395 : BasePool := (.node gPool6p17_pool17Part0391
    gPool6p17_pool17Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0396 : BasePool := (.node gPool6p17_pool17Part0388
    gPool6p17_pool17Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0397 : BasePool := (.leaf ⟨((3625, 4640, 5800), (5536,
    2615,
    -5552), (-4952, 6320, -1961)), 3, 2,
    7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0398 : BasePool := (.leaf ⟨((-7775, 140, 2800), (2156,
    5575,
    5708), (-1792, 6100, -5281)), 3, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0399 : BasePool := (.node gPool6p17_pool17Part0397
    gPool6p17_pool17Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0400 : BasePool := (.leaf ⟨((-5887, -4760, -3316), (5800,
    -4735, -3500), (116, -4820, 6713)), 3, 2, 9,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0401 : BasePool := (.leaf ⟨((-7777, 1120, 2564), (-2320,
    -6815, -4060), (1564, -4540, 6727)), 3, 2, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0402 : BasePool := (.node gPool6p17_pool17Part0400
    gPool6p17_pool17Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0403 : BasePool := (.node gPool6p17_pool17Part0399
    gPool6p17_pool17Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0404 : BasePool := (.leaf ⟨((-5975, -3640, -4400), (5576,
    -2345, -5632), (1232, -7040,
    4151)), 3, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0405 : BasePool := (.leaf ⟨((8063, 340, 1784), (20,
    -8135,
    1460), (1816, -1420, -7937)), 3,
    2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0406 : BasePool := (.node gPool6p17_pool17Part0404
    gPool6p17_pool17Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0407 : BasePool := (.leaf ⟨((6625, 4640, -1700), (-4304,
    6815, 1828), (2428, -580, 7879)), 3,
    2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0408 : BasePool := (.leaf ⟨((-3415, -7160, -2320), (1784,
    1705, -7888), (7312, -3760, 841)), 3, 2, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0409 : BasePool := (.node gPool6p17_pool17Part0407
    gPool6p17_pool17Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0410 : BasePool := (.node gPool6p17_pool17Part0406
    gPool6p17_pool17Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0411 : BasePool := (.node gPool6p17_pool17Part0403
    gPool6p17_pool17Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0412 : BasePool := (.node gPool6p17_pool17Part0396
    gPool6p17_pool17Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0413 : BasePool := (.leaf ⟨((-4543, 4840, -4924), (-5080,
    -6335, -1540),
    (-4676, 2180, 6457)), 3, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0414 : BasePool := (.leaf ⟨((-2183, -1420, -7844),
    (-2540,
    -7585, 2080),
    (-7556, 2960, 1567)), 3, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0415 : BasePool := (.node gPool6p17_pool17Part0413
    gPool6p17_pool17Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0416 : BasePool := (.leaf ⟨((-2873, -7420, 2236), (-5180,
    65,
    -6440), (5764, -3640, -4673)), 3, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0417 : BasePool := (.leaf ⟨((-1663, -7340, 3416), (6380,
    -3335,
    -4060), (4984, 1820, 6337)), 3, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0418 : BasePool := (.node gPool6p17_pool17Part0416
    gPool6p17_pool17Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0419 : BasePool := (.node gPool6p17_pool17Part0415
    gPool6p17_pool17Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0420 : BasePool := (.leaf ⟨((-5335, -5960, -2080),
    (-3256, 265, 7592), (-5408, 5720, -2519)), 3, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0421 : BasePool := (.leaf ⟨((-2519, -7360, -2792),
    (-6208, 55, 5456), (-4840, 3760, -5545)), 3, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0422 : BasePool := (.node gPool6p17_pool17Part0420
    gPool6p17_pool17Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0423 : BasePool := (.leaf ⟨((505, -8140, -1340),
    (7732, -1, 2920), (-2876, -1432, 7615)), 3, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0424 : BasePool := (.leaf ⟨((3265, 7580, -440), (6628,
    -3079, -3860), (-3704, 1172, -7295)), 3, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0425 : BasePool := (.node gPool6p17_pool17Part0423
    gPool6p17_pool17Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0426 : BasePool := (.node gPool6p17_pool17Part0422
    gPool6p17_pool17Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0427 : BasePool := (.node gPool6p17_pool17Part0419
    gPool6p17_pool17Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0428 : BasePool := (.leaf ⟨((6569,
    5008, -280), (-4400, 5975, 3640), (2408, -2744, 7415)), 3, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0429 : BasePool := (.leaf ⟨((3529, -2272,
    7120), (160, 7895, 2440), (-7472, -904, 3415)), 3, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0430 : BasePool := (.node gPool6p17_pool17Part0428
    gPool6p17_pool17Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0431 : BasePool := (.leaf ⟨((-1375, -3500,
    -7360), (7732, 1799, -2300), (2576, -7268, 2975)), 3, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0432 : BasePool := (.leaf ⟨((1927, 7364, 3220),
    (-8036, 1823, 640), (-140, -3280, 7585)), 3, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0433 : BasePool := (.node gPool6p17_pool17Part0431
    gPool6p17_pool17Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0434 : BasePool := (.node gPool6p17_pool17Part0430
    gPool6p17_pool17Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0435 : BasePool := (.leaf ⟨((7169, 4108,
    200), (-3020, 4985, 5860), (2792, -5156, 5825)), 3, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0436 : BasePool := (.leaf ⟨((-5921, 4628, -3440),
    (-5300, -2425, 5860), (2272, 6404, 4705)), 3, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0437 : BasePool := (.node gPool6p17_pool17Part0435
    gPool6p17_pool17Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0438 : BasePool := (.leaf ⟨((-5153, 4304,
    -4820), (-6304, -4703, 2540), (-1420, 5260, 6215)), 3, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0439 : BasePool := (.leaf ⟨((-4831, -5792,
    3380), (2320, 2465, 7540), (-6292, 5356, 185)), 3, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0440 : BasePool := (.node gPool6p17_pool17Part0438
    gPool6p17_pool17Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0441 : BasePool := (.node gPool6p17_pool17Part0437
    gPool6p17_pool17Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0442 : BasePool := (.node gPool6p17_pool17Part0434
    gPool6p17_pool17Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0443 : BasePool := (.node gPool6p17_pool17Part0427
    gPool6p17_pool17Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0444 : BasePool := (.node gPool6p17_pool17Part0412
    gPool6p17_pool17Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0445 : BasePool := (.leaf ⟨((-1607, 2876, -7580), (-4124,
    -6943, -1760), (-6980, 3440, 2785)), 3,
    4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0446 : BasePool := (.leaf ⟨((-2759, 2612, -7340), (-4460,
    5855, 3760), (6388, 5216, -545)), 3, 4, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0447 : BasePool := (.node gPool6p17_pool17Part0445
    gPool6p17_pool17Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0448 : BasePool := (.leaf ⟨((-2881, -7592, -1540),
    (-3080,
    -385, 7660), (-7108, 3244, -2695)), 3, 4,
    17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0449 : BasePool := (.leaf ⟨((-8095, 1660, -160), (-412,
    -2759, -7780), (-1616, -7612, 2785)), 3, 4, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0450 : BasePool := (.node gPool6p17_pool17Part0448
    gPool6p17_pool17Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0451 : BasePool := (.node gPool6p17_pool17Part0447
    gPool6p17_pool17Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0452 : BasePool := (.leaf ⟨((6215, 5380, 860), (4292,
    -4031,
    -5800), (-3356, 4808, -5825)),
    3, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0453 : BasePool := (.leaf ⟨((-5687, 5216, -2960), (5984,
    4663, -3280), (-400, -4400, -6985)), 3,
    4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0454 : BasePool := (.node gPool6p17_pool17Part0452
    gPool6p17_pool17Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0455 : BasePool := (.leaf ⟨((-6497, -5104, 220), (704,
    -1247, -8140), (5060, -6380, 1415)),
    3, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0456 : BasePool := (.leaf ⟨((5033, 6256, -1960), (5744,
    -3017, 5120), (3160, -4480, -6185)), 3, 4,
    20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0457 : BasePool := (.node gPool6p17_pool17Part0455
    gPool6p17_pool17Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0458 : BasePool := (.node gPool6p17_pool17Part0454
    gPool6p17_pool17Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0459 : BasePool := (.node gPool6p17_pool17Part0451
    gPool6p17_pool17Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0460 : BasePool := (.leaf ⟨((3193, 2876, 7060), (-1124,
    -7393, 3520), (7540,
    -2320, -2465)), 3, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0461 : BasePool := (.leaf ⟨((-4735, -3500, -5800),
    (-4820,
    6713, -116), (4760,
    3316, -5887)), 3, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0462 : BasePool := (.node gPool6p17_pool17Part0460
    gPool6p17_pool17Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0463 : BasePool := (.leaf ⟨((6905, -1796, 4172), (4540,
    2495, -6440), (140,
    7672, 3071)), 3, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0464 : BasePool := (.leaf ⟨((4985, -764, 6548), (5660,
    4705,
    -3760), (-3380, 6752,
    3361)), 3, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0465 : BasePool := (.node gPool6p17_pool17Part0463
    gPool6p17_pool17Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0466 : BasePool := (.node gPool6p17_pool17Part0462
    gPool6p17_pool17Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0467 : BasePool := (.leaf ⟨((-4985, -5932, -2876), (6380,
    -5249, -232),
    (-1660, -2360, 7745)), 3, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0468 : BasePool := (.leaf ⟨((7615, -328, 3196), (-680,
    7871,
    2428), (-3140,
    -2500, 7225)), 3, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0469 : BasePool := (.node gPool6p17_pool17Part0467
    gPool6p17_pool17Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0470 : BasePool := (.leaf ⟨((-5975, -5008, -2744), (4400,
    -6569, 2408),
    (-3640, 280, 7415)), 3, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0471 : BasePool := (.leaf ⟨((3745, 4916, 5488), (340,
    -6265,
    5380), (7360,
    -2212, -3041)), 3, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0472 : BasePool := (.node gPool6p17_pool17Part0470
    gPool6p17_pool17Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0473 : BasePool := (.node gPool6p17_pool17Part0469
    gPool6p17_pool17Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0474 : BasePool := (.node gPool6p17_pool17Part0466
    gPool6p17_pool17Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0475 : BasePool := (.node gPool6p17_pool17Part0459
    gPool6p17_pool17Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0476 : BasePool := (.leaf ⟨((8095, 848, -1436),
    (-160, -6689, -4852), (-1660, 4780, -6535)), 3, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0477 : BasePool := (.leaf ⟨((-5345, -6304, 28),
    (-6160, 5215, -1780), (1340, -1172, -8071)), 3, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0478 : BasePool := (.node gPool6p17_pool17Part0476
    gPool6p17_pool17Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0479 : BasePool := (.leaf ⟨((6535, -4036,
    3052), (1540, 6335, 5080), (-4820, -3448, 5761)), 3, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0480 : BasePool := (.leaf ⟨((7225, -4012, -116),
    (1100, 2209, -7888), (3860, 6880, 2465)), 3, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0481 : BasePool := (.node gPool6p17_pool17Part0479
    gPool6p17_pool17Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0482 : BasePool := (.node gPool6p17_pool17Part0478
    gPool6p17_pool17Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0483 : BasePool := (.leaf ⟨((1375, 6752,
    4564), (4400, -4511, 5348), (6860, 1540, -4345)), 3, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0484 : BasePool := (.leaf ⟨((2825, 6952, 3464),
    (-7400, 1289, 3448), (2360, -4280, 6665)), 3, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0485 : BasePool := (.node gPool6p17_pool17Part0483
    gPool6p17_pool17Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0486 : BasePool := (.leaf ⟨((-2425, -1508,
    -7756), (7900, -319, -2408), (140, -8120, 1535)), 3, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0487 : BasePool := (.leaf ⟨((7225, -3748, -1436),
    (-2500, -1889, -7648), (3140, 7120, -2785)), 3, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0488 : BasePool := (.node gPool6p17_pool17Part0486
    gPool6p17_pool17Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0489 : BasePool := (.node gPool6p17_pool17Part0485
    gPool6p17_pool17Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0490 : BasePool := (.node gPool6p17_pool17Part0482
    gPool6p17_pool17Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0491 : BasePool := (.leaf ⟨((2465, -1040, 7820), (4640,
    6817, -556), (-6380, 4556, 2617)), 3, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0492 : BasePool := (.leaf ⟨((-8095, -1124, 1232), (-1540,
    2695, -7660), (640, -7732, -2849)), 3, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0493 : BasePool := (.node gPool6p17_pool17Part0491
    gPool6p17_pool17Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0494 : BasePool := (.leaf ⟨((4735, -1000, 6700), (-6280,
    -3713, 3884), (2540, -7316, -2887)), 3, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0495 : BasePool := (.leaf ⟨((-7745, 2696, -1028), (2360,
    4225, -6700), (-1660, -6572, -4729)), 3, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0496 : BasePool := (.node gPool6p17_pool17Part0494
    gPool6p17_pool17Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0497 : BasePool := (.node gPool6p17_pool17Part0493
    gPool6p17_pool17Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0498 : BasePool := (.leaf ⟨((-6815, 1616, -4388), (4640,
    1375, -6700), (-580, -7988, -2041)), 3, 6,
    12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0499 : BasePool := (.leaf ⟨((7615, -2920, -1340), (-2360,
    -7423, 2764), (-2180, -2164, -7673)), 3, 6,
    14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0500 : BasePool := (.node gPool6p17_pool17Part0498
    gPool6p17_pool17Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0501 : BasePool := (.leaf ⟨((-185, -2524, -7868), (-5660,
    -5695, 1960), (-6020, 5432, -1601)),
    3, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0502 : BasePool := (.leaf ⟨((1985, 868, 7976), (7780,
    1799,
    -2132), (-1960, 8020, -385)), 3, 6, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0503 : BasePool := (.node gPool6p17_pool17Part0501
    gPool6p17_pool17Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0504 : BasePool := (.node gPool6p17_pool17Part0500
    gPool6p17_pool17Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0505 : BasePool := (.node gPool6p17_pool17Part0497
    gPool6p17_pool17Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0506 : BasePool := (.node gPool6p17_pool17Part0490
    gPool6p17_pool17Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0507 : BasePool := (.node gPool6p17_pool17Part0475
    gPool6p17_pool17Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0508 : BasePool := (.node gPool6p17_pool17Part0444
    gPool6p17_pool17Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0509 : BasePool := (.node gPool6p17_pool17Part0381
    gPool6p17_pool17Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p17_pool17Part0510 : BasePool := (.node gPool6p17_pool17Part0254
    gPool6p17_pool17Part0509)

/-- Generated certificate root. -/
noncomputable def pool17 : BasePool := gPool6p17_pool17Part0510

theorem pool17_ok : poolValid 19 29 dirs19 dirs29 pool17 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
