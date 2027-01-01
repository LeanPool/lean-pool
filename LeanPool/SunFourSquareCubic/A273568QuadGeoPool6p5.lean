/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p5 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool5` for the quad geo pool6p5 case. -/
noncomputable abbrev gPool6p5_pool5_part_0000 : BasePool := (.leaf ⟨((6337, -4984, 1820), (-3416,
    -1663, 7340), (-4060, -6380, -3335)), 4, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0001 : BasePool := (.leaf ⟨((3839, 4852, -5480), (5300,
    2425,
    5860), (5048, -6236, -1985)), 4, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0002 : BasePool := (.node gPool6p5_pool5_part_0000
    gPool6p5_pool5_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0003 : BasePool := (.leaf ⟨((-3103, -1904, 7420), (-6496,
    4897, -1460), (-4060, -6380, -3335)), 4, 1, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0004 : BasePool := (.leaf ⟨((-8135, 1460, 20), (724, 3935,
    7232), (1268, 7120, -4001)), 4, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0005 : BasePool := (.node gPool6p5_pool5_part_0003
    gPool6p5_pool5_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0006 : BasePool := (.node gPool6p5_pool5_part_0002
    gPool6p5_pool5_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0007 : BasePool := (.leaf ⟨((5281, -6100, -1792),
    (-5708, -5575, 2156), (-2800, -140, -7775)), 4, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0008 : BasePool := (.leaf ⟨((5695, -5860, -1240),
    (4964, 5575, -3548), (3352, 1700, 7361)), 4, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0009 : BasePool := (.node gPool6p5_pool5_part_0007
    gPool6p5_pool5_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0010 : BasePool := (.leaf ⟨((-7423, -1100,
    -3464), (-3380, 4985, 5660), (1336, 6500, -4927)), 4, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0011 : BasePool := (.leaf ⟨((-7511, -2320,
    2552), (3152, -2135, 7336), (-1400, 7640, 2825)), 4, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0012 : BasePool := (.node gPool6p5_pool5_part_0010
    gPool6p5_pool5_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0013 : BasePool := (.node gPool6p5_pool5_part_0009
    gPool6p5_pool5_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0014 : BasePool := (.node gPool6p5_pool5_part_0006
    gPool6p5_pool5_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0015 : BasePool := (.leaf ⟨((-6497, 5060, 704), (220, 1415,
    -8140), (-5104, -6380, -1247)), 4, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0016 : BasePool := (.leaf ⟨((-4225, -2360, 6700), (-7064,
    575,
    -4252), (748, -7900, -2311)), 4, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0017 : BasePool := (.node gPool6p5_pool5_part_0015
    gPool6p5_pool5_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0018 : BasePool := (.leaf ⟨((-7127, -1000, 4064), (-4120,
    265,
    -7160), (736, -8200, -727)), 4, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0019 : BasePool := (.leaf ⟨((-2425, -140, 7900), (-7756,
    -1535, -2408), (1508, -8120, 319)), 4, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0020 : BasePool := (.node gPool6p5_pool5_part_0018
    gPool6p5_pool5_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0021 : BasePool := (.node gPool6p5_pool5_part_0017
    gPool6p5_pool5_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0022 : BasePool := (.leaf ⟨((3593, -3080, -6776), (3080,
    7465,
    -1760), (6776, -1760, 4393)), 4, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0023 : BasePool := (.leaf ⟨((2311, -6700, -4252), (-748,
    4225,
    -7064), (7900, 2360, 575)), 4, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0024 : BasePool := (.node gPool6p5_pool5_part_0022
    gPool6p5_pool5_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0025 : BasePool := (.leaf ⟨((5879, -5480, -1928), (5272,
    6185,
    -1504), (2440, -160, 7895)), 4, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0026 : BasePool := (.leaf ⟨((-3625, -4640, 5800), (-3616,
    -4535, -5888), (6488, -5120, -41)), 4, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0027 : BasePool := (.node gPool6p5_pool5_part_0025
    gPool6p5_pool5_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0028 : BasePool := (.node gPool6p5_pool5_part_0024
    gPool6p5_pool5_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0029 : BasePool := (.node gPool6p5_pool5_part_0021
    gPool6p5_pool5_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0030 : BasePool := (.node gPool6p5_pool5_part_0014
    gPool6p5_pool5_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0031 : BasePool := (.leaf ⟨((-3193, 7540, -1124), (-7060,
    -2465, 3520), (2876, 2320, 7393)),
    4, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0032 : BasePool := (.leaf ⟨((7775, -140, 2800), (-2324,
    4295,
    6668), (-1568, -7060, 4001)), 4, 2,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0033 : BasePool := (.node gPool6p5_pool5_part_0031
    gPool6p5_pool5_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0034 : BasePool := (.leaf ⟨((-6265, 5260, 1180), (2956,
    4865,
    -5992), (-4508, -4120, -5569)), 4,
    2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0035 : BasePool := (.leaf ⟨((-6497, 4400, -2596), (1760,
    -2015, -7820), (-4796, -6700, 647)), 4, 2,
    15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0036 : BasePool := (.node gPool6p5_pool5_part_0034
    gPool6p5_pool5_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0037 : BasePool := (.node gPool6p5_pool5_part_0033
    gPool6p5_pool5_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0038 : BasePool := (.leaf ⟨((-479, 8240, 428), (-8128,
    -545,
    1396), (1420, -340, 8135)),
    4, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0039 : BasePool := (.leaf ⟨((3103, -7420, 1904), (-4060,
    -3335, -6380), (6496, 1460, -4897)), 4,
    2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0040 : BasePool := (.node gPool6p5_pool5_part_0038
    gPool6p5_pool5_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0041 : BasePool := (.leaf ⟨((6209, -1340, -5288), (-1988,
    6905, -4084), (5080, 4340, 4865)),
    4, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0042 : BasePool := (.leaf ⟨((7511, -80, 3448), (3248,
    -2615,
    -7136), (1160, 7840, -2345)), 4, 2,
    16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0043 : BasePool := (.node gPool6p5_pool5_part_0041
    gPool6p5_pool5_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0044 : BasePool := (.node gPool6p5_pool5_part_0040
    gPool6p5_pool5_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0045 : BasePool := (.node gPool6p5_pool5_part_0037
    gPool6p5_pool5_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0046 : BasePool := (.leaf ⟨((-2233, 1780, 7756), (-6380,
    -5215, -640), (4756,
    -6160, 2783)), 4, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0047 : BasePool := (.leaf ⟨((3881, -7160, 1408), (-6392,
    -4105, -3256), (3520, 440,
    -7465)), 4, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0048 : BasePool := (.node gPool6p5_pool5_part_0046
    gPool6p5_pool5_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0049 : BasePool := (.leaf ⟨((809, -8000, 1912), (-5312,
    -1975,
    -6016), (6280,
    -640, -5335)), 4, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0050 : BasePool := (.leaf ⟨((1601, -6020, -5432), (-7868,
    185,
    -2524), (1960, 5660,
    -5695)), 4, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0051 : BasePool := (.node gPool6p5_pool5_part_0049
    gPool6p5_pool5_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0052 : BasePool := (.node gPool6p5_pool5_part_0048
    gPool6p5_pool5_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0053 : BasePool := (.leaf ⟨((-3671, 7400, 272), (-5272,
    -2825,
    5704),
    (5200, 2360, 5975)), 4, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0054 : BasePool := (.leaf ⟨((6049, -4960, -2668), (-368,
    -4255, 7076),
    (-5620, -5060, -3335)), 4, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0055 : BasePool := (.node gPool6p5_pool5_part_0053
    gPool6p5_pool5_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0056 : BasePool := (.leaf ⟨((-7127, -4120, -736), (1000,
    -265,
    -8200), (4064, -7160, 727)), 4, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0057 : BasePool := (.leaf ⟨((-4025, 3140, 6500), (7196,
    2335,
    3328),
    (-572, 7280, -3871)), 4, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0058 : BasePool := (.node gPool6p5_pool5_part_0056
    gPool6p5_pool5_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0059 : BasePool := (.node gPool6p5_pool5_part_0055
    gPool6p5_pool5_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0060 : BasePool := (.node gPool6p5_pool5_part_0052
    gPool6p5_pool5_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0061 : BasePool := (.node gPool6p5_pool5_part_0045
    gPool6p5_pool5_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0062 : BasePool := (.node gPool6p5_pool5_part_0030
    gPool6p5_pool5_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0063 : BasePool := (.leaf ⟨((-5575,
    -140, 6100), (4876, 4865, 4568), (-3668, 6680, -3199)), 4, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0064 : BasePool := (.leaf ⟨((4183, -7120,
    344), (-3760, -1865, 7120), (-6056, -3760, -4183)), 4, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0065 : BasePool := (.node gPool6p5_pool5_part_0063
    gPool6p5_pool5_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0066 : BasePool := (.leaf ⟨((3905,
    -5240, -5060), (3224, -3905, 6532), (-6532, -5060, 199)), 4, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0067 : BasePool := (.leaf ⟨((5951, -200,
    -5732), (4168, 5825, 4124), (3940, -5860, 4295)), 4, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0068 : BasePool := (.node gPool6p5_pool5_part_0066
    gPool6p5_pool5_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0069 : BasePool := (.node gPool6p5_pool5_part_0065
    gPool6p5_pool5_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0070 : BasePool := (.leaf ⟨((-4343, 1880, 6776), (-6440,
    2135,
    -4720), (-2824, -7760, 343)), 4, 2, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0071 : BasePool := (.leaf ⟨((7873, 1820, 1736), (-1820,
    185,
    8060), (1736, -8060, 577)), 4, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0072 : BasePool := (.node gPool6p5_pool5_part_0070
    gPool6p5_pool5_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0073 : BasePool := (.leaf ⟨((-7615, -3140, -680), (-3196,
    7225, 2428), (-328, 2500, -7871)), 4, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0074 : BasePool := (.leaf ⟨((4345, -5740, -4060), (2156,
    -3455, 7192), (-6692, -4840, -319)), 4, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0075 : BasePool := (.node gPool6p5_pool5_part_0073
    gPool6p5_pool5_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0076 : BasePool := (.node gPool6p5_pool5_part_0072
    gPool6p5_pool5_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0077 : BasePool := (.node gPool6p5_pool5_part_0069
    gPool6p5_pool5_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0078 : BasePool := (.leaf ⟨((4543, -5080, 4676), (-4840,
    -6335, -2180), (4924, -1540, -6457)), 4,
    3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0079 : BasePool := (.leaf ⟨((2687, -7400, -2516), (7400,
    3265,
    -1700), (2516, -1700, 7687)), 4, 3, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0080 : BasePool := (.node gPool6p5_pool5_part_0078
    gPool6p5_pool5_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0081 : BasePool := (.leaf ⟨((-3839, 6860, 2552), (7052,
    2695,
    3364), (1960, 3740, -7105)), 4, 3, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0082 : BasePool := (.leaf ⟨((5569, -1180, -5992), (-4508,
    -6265, -2956), (-4120, 5260, -4865)), 4, 3, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0083 : BasePool := (.node gPool6p5_pool5_part_0081
    gPool6p5_pool5_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0084 : BasePool := (.node gPool6p5_pool5_part_0080
    gPool6p5_pool5_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0085 : BasePool := (.leaf ⟨((-6647, -1960, -4504), (280,
    7415,
    -3640), (4904, -3080,
    -5897)), 4, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0086 : BasePool := (.leaf ⟨((8225, 640, -500), (-784, 7585,
    -3188), (212, 3220, 7609)), 4,
    3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0087 : BasePool := (.node gPool6p5_pool5_part_0085
    gPool6p5_pool5_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0088 : BasePool := (.leaf ⟨((3839, 1960, -7052), (2552,
    7105,
    3364), (6860, -3740, 2695)), 4,
    3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0089 : BasePool := (.leaf ⟨((-3103, 1540, 7504), (-4060,
    6535,
    -3020), (-6496, -4820, -1697)), 4, 3,
    10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0090 : BasePool := (.node gPool6p5_pool5_part_0088
    gPool6p5_pool5_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0091 : BasePool := (.node gPool6p5_pool5_part_0087
    gPool6p5_pool5_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0092 : BasePool := (.node gPool6p5_pool5_part_0084
    gPool6p5_pool5_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0093 : BasePool := (.node gPool6p5_pool5_part_0077
    gPool6p5_pool5_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0094 : BasePool := (.leaf ⟨((5047, 800, -6496), (1760,
    7735,
    2320),
    (6304, -2800, 4553)), 4, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0095 : BasePool := (.leaf ⟨((-6401, -1420, -5032), (5132,
    -185, -6476),
    (1000, -8140, 1025)), 4, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0096 : BasePool := (.node gPool6p5_pool5_part_0094
    gPool6p5_pool5_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0097 : BasePool := (.leaf ⟨((4409, -6980, 388), (-3812,
    -2785,
    -6784), (5860, 3440, -4705)), 4, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0098 : BasePool := (.leaf ⟨((7967, -1340, 1744), (1180,
    8135,
    860),
    (-1856, -580, 8033)), 4, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0099 : BasePool := (.node gPool6p5_pool5_part_0097
    gPool6p5_pool5_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0100 : BasePool := (.node gPool6p5_pool5_part_0096
    gPool6p5_pool5_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0101 : BasePool := (.leaf ⟨((4777, -2800, -6136), (1040,
    7735, -2720), (6664, 800, 4823)), 4, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0102 : BasePool := (.leaf ⟨((-7489, -2948, -1880), (-580,
    -3335,
    7540), (-3448, 6964, 2815)), 4, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0103 : BasePool := (.node gPool6p5_pool5_part_0101
    gPool6p5_pool5_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0104 : BasePool := (.leaf ⟨((3937, -7216, 860), (5216,
    3487,
    5380), (-5060, -2020, 6215)), 4, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0105 : BasePool := (.leaf ⟨((7073, 2836, -3200), (-2036,
    7673,
    2300),
    (3760, -1180, 7265)), 4, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0106 : BasePool := (.node gPool6p5_pool5_part_0104
    gPool6p5_pool5_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0107 : BasePool := (.node gPool6p5_pool5_part_0103
    gPool6p5_pool5_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0108 : BasePool := (.node gPool6p5_pool5_part_0100
    gPool6p5_pool5_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0109 : BasePool := (.leaf ⟨((6881, 592, 4540), (800,
    -8225, -140), (4508, 556, -6905)), 4, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0110 : BasePool := (.leaf ⟨((2785, -7780, -160), (-7612,
    -2759,
    1660), (-1616, -412, -8095)), 4, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0111 : BasePool := (.node gPool6p5_pool5_part_0109
    gPool6p5_pool5_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0112 : BasePool := (.leaf ⟨((-5575, -1700, 5860), (-3772,
    -5279, -5120), (4796, -6128, 2785)), 4, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0113 : BasePool := (.leaf ⟨((-4511, 5348, 4400), (-1540,
    4345,
    -6860), (-6752, -4564, -1375)), 4, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0114 : BasePool := (.node gPool6p5_pool5_part_0112
    gPool6p5_pool5_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0115 : BasePool := (.node gPool6p5_pool5_part_0111
    gPool6p5_pool5_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0116 : BasePool := (.leaf ⟨((-6535, -4820, 1540),
    (3052, -5761, -5080), (4036, -3448, 6335)), 4, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0117 : BasePool := (.leaf ⟨((7105, 1160, -4060), (472,
    7679, 3020), (4196, -2828, 6535)), 4, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0118 : BasePool := (.node gPool6p5_pool5_part_0116
    gPool6p5_pool5_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0119 : BasePool := (.leaf ⟨((2233, 2156, -7660), (-4756,
    -6017, -3080), (-6380, 5240, -385)), 4, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0120 : BasePool := (.leaf ⟨((-2881, 7108, -3080), (1540,
    -2695, -7660), (-7592, -3244, -385)), 4, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0121 : BasePool := (.node gPool6p5_pool5_part_0119
    gPool6p5_pool5_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0122 : BasePool := (.node gPool6p5_pool5_part_0118
    gPool6p5_pool5_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0123 : BasePool := (.node gPool6p5_pool5_part_0115
    gPool6p5_pool5_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0124 : BasePool := (.node gPool6p5_pool5_part_0108
    gPool6p5_pool5_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0125 : BasePool := (.node gPool6p5_pool5_part_0093
    gPool6p5_pool5_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0126 : BasePool := (.node gPool6p5_pool5_part_0062
    gPool6p5_pool5_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0127 : BasePool := (.leaf ⟨((5033, -5744, 3160), (6256,
    3017,
    -4480), (1960, 5120, 6185)), 4, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0128 : BasePool := (.leaf ⟨((6143, 1576, -5300), (4376,
    3457,
    6100), (3380, -7340, 1735)), 4, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0129 : BasePool := (.node gPool6p5_pool5_part_0127
    gPool6p5_pool5_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0130 : BasePool := (.leaf ⟨((-1849, 7732, 2260), (3020,
    2815,
    -7160), (-7468, -776, -3455)), 4, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0131 : BasePool := (.leaf ⟨((-5879, -3928, 4280), (-5800,
    3625, -4640), (328, -6304, -5335)), 4, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0132 : BasePool := (.node gPool6p5_pool5_part_0130
    gPool6p5_pool5_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0133 : BasePool := (.node gPool6p5_pool5_part_0129
    gPool6p5_pool5_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0134 : BasePool := (.leaf ⟨((7895, 2440, 160), (1928,
    -5879,
    -5480), (-1504, 5272, -6185)), 4, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0135 : BasePool := (.leaf ⟨((-7585, 3280, -140), (2912,
    6559,
    -4100), (-1516, -3812, -7175)), 4, 4, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0136 : BasePool := (.node gPool6p5_pool5_part_0134
    gPool6p5_pool5_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0137 : BasePool := (.leaf ⟨((6521, -428, -5060), (4460,
    -3455,
    6040), (-2428, -7496, -2495)), 4, 4, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0138 : BasePool := (.leaf ⟨((6559, 4988, -640), (1820,
    -3335,
    -7340), (-4688, 5684, -3745)), 4, 4, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0139 : BasePool := (.node gPool6p5_pool5_part_0137
    gPool6p5_pool5_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0140 : BasePool := (.node gPool6p5_pool5_part_0136
    gPool6p5_pool5_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0141 : BasePool := (.node gPool6p5_pool5_part_0133
    gPool6p5_pool5_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0142 : BasePool := (.leaf ⟨((-5545, 3760, 4840), (-4208,
    -7081, 680), (4456, -2008,
    6665)), 4, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0143 : BasePool := (.leaf ⟨((-4777, 6136, 2800), (-6664,
    -4823, -800), (1040, -2720,
    7735)), 4, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0144 : BasePool := (.node gPool6p5_pool5_part_0142
    gPool6p5_pool5_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0145 : BasePool := (.leaf ⟨((6335, -5180, -1160), (-4988,
    -5191, -4060), (1816,
    3812, -7105)), 4, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0146 : BasePool := (.leaf ⟨((-7673, -2836, -1180), (2036,
    -7073, 3760), (-2300,
    3200, 7265)), 4, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0147 : BasePool := (.node gPool6p5_pool5_part_0145
    gPool6p5_pool5_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0148 : BasePool := (.node gPool6p5_pool5_part_0144
    gPool6p5_pool5_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0149 : BasePool := (.leaf ⟨((-2233, 6844, 4060), (956,
    4417,
    -6920),
    (-7900, -1400, -1985)), 4, 4, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0150 : BasePool := (.leaf ⟨((-7169, -4108, 200), (3020,
    -4985,
    5860),
    (-2792, 5156, 5825)), 4, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0151 : BasePool := (.node gPool6p5_pool5_part_0149
    gPool6p5_pool5_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0152 : BasePool := (.leaf ⟨((-2495, -424, 7868), (-6440,
    4865,
    -1780), (-4540, -6668, -1799)), 4, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0153 : BasePool := (.leaf ⟨((-2335, 1180, 7840), (-3140,
    7367,
    -2044), (-7280, -3556, -1633)), 4, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0154 : BasePool := (.node gPool6p5_pool5_part_0152
    gPool6p5_pool5_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0155 : BasePool := (.node gPool6p5_pool5_part_0151
    gPool6p5_pool5_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0156 : BasePool := (.node gPool6p5_pool5_part_0148
    gPool6p5_pool5_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0157 : BasePool := (.node gPool6p5_pool5_part_0141
    gPool6p5_pool5_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0158 : BasePool := (.leaf ⟨((545,
    4672, 6796), (-3760, -5921, 4372), (7340, -3380, 1735)), 4, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0159 : BasePool := (.leaf ⟨((5695, -3352,
    4964), (1240, 7361, 3548), (-5860, -1700, 5575)), 4, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0160 : BasePool := (.node gPool6p5_pool5_part_0158
    gPool6p5_pool5_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0161 : BasePool := (.leaf ⟨((2015, -8000,
    -500), (-4400, -673, -6964), (6700, 1964, -4423)), 4, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0162 : BasePool := (.leaf ⟨((7105, 3896, 1628),
    (1160, -4865, 6580), (4060, -5428, -4729)), 4, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0163 : BasePool := (.node gPool6p5_pool5_part_0161
    gPool6p5_pool5_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0164 : BasePool := (.node gPool6p5_pool5_part_0160
    gPool6p5_pool5_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0165 : BasePool := (.leaf ⟨((2465,
    -6380, -4640), (-1420, 4423, -6836), (7760, 2836, 223)), 4, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0166 : BasePool := (.leaf ⟨((-3335, 7340,
    1820), (-6380, -1663, -4984), (-4060, -3416, 6337)), 4, 5, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0167 : BasePool := (.node gPool6p5_pool5_part_0165
    gPool6p5_pool5_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0168 : BasePool := (.leaf ⟨((7105,
    1508, 3944), (-2140, -5369, 5908), (3640, -6100, -4225)), 4, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0169 : BasePool := (.leaf ⟨((-1015,
    7816, 2488), (1160, -2345, 7840), (8120, 1312, -809)), 4, 5, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0170 : BasePool := (.node gPool6p5_pool5_part_0168
    gPool6p5_pool5_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0171 : BasePool := (.node gPool6p5_pool5_part_0167
    gPool6p5_pool5_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0172 : BasePool := (.node gPool6p5_pool5_part_0164
    gPool6p5_pool5_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0173 : BasePool := (.leaf ⟨((6185, 2920, -4640), (5480,
    -3497,
    5104), (-160, -6896, -4553)), 4, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0174 : BasePool := (.leaf ⟨((7735, 1040, 2720), (2800,
    -4777,
    -6136), (800, 6664, -4823)), 4, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0175 : BasePool := (.node gPool6p5_pool5_part_0173
    gPool6p5_pool5_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0176 : BasePool := (.leaf ⟨((-5855, -4276, 3968), (4460,
    -6905, -860), (3760, 1532, 7199)), 4, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0177 : BasePool := (.leaf ⟨((4985,
    -764, -6548), (5660, 4705, 3760), (3380, -6752, 3361)), 4, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0178 : BasePool := (.node gPool6p5_pool5_part_0176
    gPool6p5_pool5_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0179 : BasePool := (.node gPool6p5_pool5_part_0175
    gPool6p5_pool5_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0180 : BasePool := (.leaf ⟨((-3335, 5684, 4988), (-7340,
    -3745, -640), (1820, -4688, 6559)), 4, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0181 : BasePool := (.leaf ⟨((7105, 1628, 3896), (4060,
    -4729,
    -5428), (1160, 6580, -4865)), 4, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0182 : BasePool := (.node gPool6p5_pool5_part_0180
    gPool6p5_pool5_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0183 : BasePool := (.leaf ⟨((-7585, -3188, 784), (-3220,
    7609,
    -212), (-640, -500, -8225)), 4, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0184 : BasePool := (.leaf ⟨((2695, 1124, -7732), (-1540,
    8095,
    640), (7660, 1232, 2849)), 4, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0185 : BasePool := (.node gPool6p5_pool5_part_0183
    gPool6p5_pool5_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0186 : BasePool := (.node gPool6p5_pool5_part_0182
    gPool6p5_pool5_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0187 : BasePool := (.node gPool6p5_pool5_part_0179
    gPool6p5_pool5_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0188 : BasePool := (.node gPool6p5_pool5_part_0172
    gPool6p5_pool5_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0189 : BasePool := (.node gPool6p5_pool5_part_0157
    gPool6p5_pool5_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0190 : BasePool := (.leaf ⟨((-6815, 3248, -3364), (-4480,
    -6239, 3052), (-1340, 4340,
    6905)), 4, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0191 : BasePool := (.leaf ⟨((-3935, -5440, 4820), (3760,
    3167,
    6644), (-6220, 5356, 967)),
    4, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0192 : BasePool := (.node gPool6p5_pool5_part_0190
    gPool6p5_pool5_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0193 : BasePool := (.leaf ⟨((-7265, -1180, -3760), (2300,
    -7673, -2036), (-3200, -2836,
    7073)), 4, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0194 : BasePool := (.leaf ⟨((-3625, -4952, 5536), (-5800,
    -1961, -5552), (4640, -6320,
    -2615)), 4, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0195 : BasePool := (.node gPool6p5_pool5_part_0193
    gPool6p5_pool5_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0196 : BasePool := (.node gPool6p5_pool5_part_0192
    gPool6p5_pool5_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0197 : BasePool := (.leaf ⟨((1985, -5048, -6236), (-5480,
    3839, -4852),
    (5860, 5300, -2425)), 4, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0198 : BasePool := (.leaf ⟨((8135, -860, 1180), (580, 8033,
    1856), (-1340,
    -1744, 7967)), 4, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0199 : BasePool := (.node gPool6p5_pool5_part_0197
    gPool6p5_pool5_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0200 : BasePool := (.leaf ⟨((1345, -7192, -3844), (1240,
    4031,
    -7108),
    (8060, 580, 1735)), 4, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0201 : BasePool := (.leaf ⟨((-4865, -4876, 4568), (140,
    5575,
    6100), (-6680,
    3668, -3199)), 4, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0202 : BasePool := (.node gPool6p5_pool5_part_0200
    gPool6p5_pool5_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0203 : BasePool := (.node gPool6p5_pool5_part_0199
    gPool6p5_pool5_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0204 : BasePool := (.node gPool6p5_pool5_part_0196
    gPool6p5_pool5_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0205 : BasePool := (.leaf ⟨((-7585, -2708, -1856), (-1420,
    6919, -4292), (2960, -3620, -6815)), 4, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0206 : BasePool := (.leaf ⟨((8105, 1576, -368), (-1240,
    7255,
    3760), (1040, -3632, 7351)), 4, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0207 : BasePool := (.node gPool6p5_pool5_part_0205
    gPool6p5_pool5_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0208 : BasePool := (.leaf ⟨((4705, -6784, -388), (3440,
    2785,
    -6980), (5860, 3812, 4409)), 4, 6, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0209 : BasePool := (.leaf ⟨((6215, -4652, 2836), (4820,
    2689,
    -6152),
    (2540, 6280, 4735)), 4, 6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0210 : BasePool := (.node gPool6p5_pool5_part_0208
    gPool6p5_pool5_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0211 : BasePool := (.node gPool6p5_pool5_part_0207
    gPool6p5_pool5_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0212 : BasePool := (.leaf ⟨((8135, 1420, 340), (-1460,
    7937,
    1784), (-20, -1816, 8063)), 4, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0213 : BasePool := (.leaf ⟨((-3335, 308, 7556), (-6380,
    4319,
    -2992),
    (-4060, -7040, -1505)), 4, 6, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0214 : BasePool := (.node gPool6p5_pool5_part_0212
    gPool6p5_pool5_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0215 : BasePool := (.leaf ⟨((-6215, -2332, -4924), (2020,
    5951,
    -5368), (5060, -5240, -3905)), 4, 6, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0216 : BasePool := (.leaf ⟨((4959, 0, 6612), (0, -8265, 0),
    (6612,
    0, -4959)), 0, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0217 : BasePool := (.node gPool6p5_pool5_part_0215
    gPool6p5_pool5_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0218 : BasePool := (.node gPool6p5_pool5_part_0214
    gPool6p5_pool5_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0219 : BasePool := (.node gPool6p5_pool5_part_0211
    gPool6p5_pool5_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0220 : BasePool := (.node gPool6p5_pool5_part_0204
    gPool6p5_pool5_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0221 : BasePool := (.leaf ⟨((6525, -4350, -2610),
    (-2610, -6525, 4350), (-4350, -2610, -6525)), 0, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0222 : BasePool := (.leaf ⟨((-6061, 1102, -5510),
    (5510, 2755, -5510), (1102, -7714, -2755)), 4, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0223 : BasePool := (.node gPool6p5_pool5_part_0221
    gPool6p5_pool5_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0224 : BasePool := (.leaf ⟨((-6061, 1102, 5510),
    (5510, 2755, 5510), (-1102, 7714, -2755)), 3, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0225 : BasePool := (.leaf ⟨((-6061, 5510, -1102), (-1102,
    -2755, -7714), (-5510, -5510, 2755)), 1, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0226 : BasePool := (.node gPool6p5_pool5_part_0224
    gPool6p5_pool5_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0227 : BasePool := (.node gPool6p5_pool5_part_0223
    gPool6p5_pool5_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0228 : BasePool := (.leaf ⟨((5985, -5700, 0),
    (-5700, -5985, 0), (0, 0, -8265)), 0, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0229 : BasePool := (.leaf ⟨((-3135, 3420, 6840), (3420,
    -5985,
    4560), (6840, 4560, 855)), 0, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0230 : BasePool := (.node gPool6p5_pool5_part_0228
    gPool6p5_pool5_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0231 : BasePool := (.leaf ⟨((-5985, -3420, 4560), (-3420,
    -3135,
    -6840), (4560, -6840, 855)), 0, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0232 : BasePool := (.leaf ⟨((-5985, 4560, 3420), (4560,
    855,
    6840),
    (3420, 6840, -3135)), 0, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0233 : BasePool := (.node gPool6p5_pool5_part_0231
    gPool6p5_pool5_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0234 : BasePool := (.node gPool6p5_pool5_part_0230
    gPool6p5_pool5_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0235 : BasePool := (.node gPool6p5_pool5_part_0227
    gPool6p5_pool5_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0236 : BasePool := (.leaf ⟨((7105, 1160, -4060),
    (1160, 7105, 4060), (4060, -4060, 5945)), 4, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0237 : BasePool := (.leaf ⟨((3335, 7540, 580), (-6380,
    2465, 4640), (4060, -2320, 6815)), 4, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0238 : BasePool := (.node gPool6p5_pool5_part_0236
    gPool6p5_pool5_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0239 : BasePool := (.leaf ⟨((3335, 580, -7540), (4060,
    6815, 2320), (6380, -4640, 2465)), 3, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0240 : BasePool := (.leaf ⟨((-6815, -580, -4640), (-4060,
    -3335,
    6380), (-2320, 7540, 2465)), 3, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0241 : BasePool := (.node gPool6p5_pool5_part_0239
    gPool6p5_pool5_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0242 : BasePool := (.node gPool6p5_pool5_part_0238
    gPool6p5_pool5_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0243 : BasePool := (.leaf ⟨((3625, -4640, -5800),
    (-4640, 3625, -5800), (5800, 5800, -1015)), 2, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0244 : BasePool := (.leaf ⟨((6003, 5046, -2610), (-4350,
    6525, 2610), (3654, -522, 7395)), 0, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0245 : BasePool := (.node gPool6p5_pool5_part_0243
    gPool6p5_pool5_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0246 : BasePool := (.leaf ⟨((-5795, -5890, 190), (2090,
    -1805, 7790), (-5510, 5510, 2755)), 3, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0247 : BasePool := (.leaf ⟨((6815, -2320, -4060), (-4640,
    -2465, -6380), (580, 7540, -3335)), 1, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0248 : BasePool := (.node gPool6p5_pool5_part_0246
    gPool6p5_pool5_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0249 : BasePool := (.node gPool6p5_pool5_part_0245
    gPool6p5_pool5_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0250 : BasePool := (.node gPool6p5_pool5_part_0242
    gPool6p5_pool5_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0251 : BasePool := (.node gPool6p5_pool5_part_0235
    gPool6p5_pool5_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0252 : BasePool := (.node gPool6p5_pool5_part_0220
    gPool6p5_pool5_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0253 : BasePool := (.node gPool6p5_pool5_part_0189
    gPool6p5_pool5_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0254 : BasePool := (.node gPool6p5_pool5_part_0126
    gPool6p5_pool5_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0255 : BasePool := (.leaf ⟨((1827, -4350, -6786), (-1914,
    6525, -4698), (7830, 2610, 435)), 0, 3,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0256 : BasePool := (.leaf ⟨((8265, 0, 0), (0, 8151, -1368),
    (0, 1368, 8151)), 0, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0257 : BasePool := (.node gPool6p5_pool5_part_0255
    gPool6p5_pool5_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0258 : BasePool := (.leaf ⟨((-6815, 4060, 2320), (-580,
    3335,
    -7540), (-4640, -6380, -2465)), 1, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0259 : BasePool := (.leaf ⟨((7885, 2090, -1330), (-1330,
    7315,
    3610), (2090, -3230, 7315)), 4, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0260 : BasePool := (.node gPool6p5_pool5_part_0258
    gPool6p5_pool5_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0261 : BasePool := (.node gPool6p5_pool5_part_0257
    gPool6p5_pool5_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0262 : BasePool := (.leaf ⟨((855, 4560, -6840), (2736,
    6327,
    4560), (7752, -2736, -855)), 0, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0263 : BasePool := (.leaf ⟨((3135, 6840, -3420), (-6840,
    4161,
    2052), (3420, 2052, 7239)), 0, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0264 : BasePool := (.node gPool6p5_pool5_part_0262
    gPool6p5_pool5_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0265 : BasePool := (.leaf ⟨((7315, -3230, -2090), (3610,
    7315,
    1330), (1330, -2090, 7885)), 1, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0266 : BasePool := (.leaf ⟨((-7885, 190, -2470), (-2470,
    -1235, 7790), (-190, 8170, 1235)), 3, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0267 : BasePool := (.node gPool6p5_pool5_part_0265
    gPool6p5_pool5_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0268 : BasePool := (.node gPool6p5_pool5_part_0264
    gPool6p5_pool5_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0269 : BasePool := (.node gPool6p5_pool5_part_0261
    gPool6p5_pool5_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0270 : BasePool := (.leaf ⟨((-4959, 6612, 0), (-4788,
    -3591,
    -5700), (-4560, -3420, 5985)), 0, 4,
    0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0271 : BasePool := (.leaf ⟨((-6525, -4350, 2610), (-1914,
    -1827, -7830), (4698, -6786, 435)), 0, 1, 20,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0272 : BasePool := (.node gPool6p5_pool5_part_0270
    gPool6p5_pool5_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0273 : BasePool := (.leaf ⟨((5985, 5700, 0), (-3420, 3591,
    -6612), (-4560, 4788, 4959)), 0, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0274 : BasePool := (.leaf ⟨((-5795, 190, 5890), (-5510,
    2755,
    -5510), (-2090, -7790, -1805)), 1, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0275 : BasePool := (.node gPool6p5_pool5_part_0273
    gPool6p5_pool5_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0276 : BasePool := (.node gPool6p5_pool5_part_0272
    gPool6p5_pool5_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0277 : BasePool := (.leaf ⟨((-6327, 2736, 4560), (4560,
    -855,
    6840), (2736, 7752, -855)), 0, 4, 0,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0278 : BasePool := (.leaf ⟨((-7239, -3420, 2052), (-3420,
    3135, -6840), (2052, -6840, -4161)), 0, 3, 0,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0279 : BasePool := (.node gPool6p5_pool5_part_0277
    gPool6p5_pool5_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0280 : BasePool := (.leaf ⟨((7511, 1160, -3248), (2552,
    -7105,
    3364), (-2320, -4060, -6815)), 2, 3,
    12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0281 : BasePool := (.leaf ⟨((3325, 3610, -6650), (-5890,
    -3325, -4750), (-4750, 6650, 1235)), 1, 0, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0282 : BasePool := (.node gPool6p5_pool5_part_0280
    gPool6p5_pool5_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0283 : BasePool := (.node gPool6p5_pool5_part_0279
    gPool6p5_pool5_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0284 : BasePool := (.node gPool6p5_pool5_part_0276
    gPool6p5_pool5_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0285 : BasePool := (.node gPool6p5_pool5_part_0269
    gPool6p5_pool5_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0286 : BasePool := (.leaf ⟨((3591, 5700, -4788), (-3420,
    5985,
    4560), (6612,
    0, 4959)), 0, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0287 : BasePool := (.leaf ⟨((-6003, -3654, 4350), (-2610,
    7395, 2610), (-5046, 522,
    -6525)), 0, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0288 : BasePool := (.node gPool6p5_pool5_part_0286
    gPool6p5_pool5_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0289 : BasePool := (.leaf ⟨((2755, -7790, 190), (-5510,
    -1805,
    5890), (-5510,
    -2090, -5795)), 1, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0290 : BasePool := (.leaf ⟨((7875, 2250, -1110), (-1890,
    7725,
    2250), (1650, -1890,
    7875)), 0, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0291 : BasePool := (.node gPool6p5_pool5_part_0289
    gPool6p5_pool5_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0292 : BasePool := (.node gPool6p5_pool5_part_0288
    gPool6p5_pool5_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0293 : BasePool := (.leaf ⟨((435, 7830, 2610), (-6786,
    1827,
    -4350),
    (-4698, -1914, 6525)), 0, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0294 : BasePool := (.leaf ⟨((-377, -7540, -3364), (580,
    3335,
    -7540), (8236,
    -580, 377)), 4, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0295 : BasePool := (.node gPool6p5_pool5_part_0293
    gPool6p5_pool5_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0296 : BasePool := (.leaf ⟨((-6525, -4950, 1110), (-2610,
    1725, -7650), (4350,
    -6390, -2925)), 0, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0297 : BasePool := (.leaf ⟨((5715, 2610, 5370), (-90,
    -7395,
    3690), (5970, -2610,
    -5085)), 0, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0298 : BasePool := (.node gPool6p5_pool5_part_0296
    gPool6p5_pool5_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0299 : BasePool := (.node gPool6p5_pool5_part_0295
    gPool6p5_pool5_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0300 : BasePool := (.node gPool6p5_pool5_part_0292
    gPool6p5_pool5_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0301 : BasePool := (.leaf ⟨((-4959, 0, 6612), (-4560,
    -5985,
    -3420), (4788, -5700, 3591)), 0, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0302 : BasePool := (.leaf ⟨((-7105, 1508, 3944), (4060,
    319,
    7192),
    (1160, 8120, -1015)), 1, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0303 : BasePool := (.node gPool6p5_pool5_part_0301
    gPool6p5_pool5_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0304 : BasePool := (.leaf ⟨((7105, 1160, 4060), (-3944,
    -1015,
    7192),
    (1508, -8120, -319)), 3, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0305 : BasePool := (.leaf ⟨((-5249, 232, 6380), (-5800,
    -3625,
    -4640), (2668,
    -7424, 2465)), 2, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0306 : BasePool := (.node gPool6p5_pool5_part_0304
    gPool6p5_pool5_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0307 : BasePool := (.node gPool6p5_pool5_part_0303
    gPool6p5_pool5_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0308 : BasePool := (.leaf ⟨((-7315, 3610, 1330), (3610,
    5453,
    5054),
    (1330, 5054, -6403)), 4, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0309 : BasePool := (.leaf ⟨((5985, -3420, 4560), (1596,
    7353,
    3420), (-5472,
    -1596, 5985)), 0, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0310 : BasePool := (.node gPool6p5_pool5_part_0308
    gPool6p5_pool5_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0311 : BasePool := (.leaf ⟨((1015, -8120, -1160), (-5800,
    -1537, 5684),
    (-5800, 116, -5887)), 1, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0312 : BasePool := (.leaf ⟨((-4553, 2320, -6496), (-2320,
    6815, 4060), (6496,
    4060, -3103)), 2, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0313 : BasePool := (.node gPool6p5_pool5_part_0311
    gPool6p5_pool5_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0314 : BasePool := (.node gPool6p5_pool5_part_0310
    gPool6p5_pool5_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0315 : BasePool := (.node gPool6p5_pool5_part_0307
    gPool6p5_pool5_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0316 : BasePool := (.node gPool6p5_pool5_part_0300
    gPool6p5_pool5_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0317 : BasePool := (.node gPool6p5_pool5_part_0285
    gPool6p5_pool5_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0318 : BasePool := (.leaf ⟨((7395, -2610,
    2610), (3690, 5085, -5370), (90, 5970, 5715)), 0, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0319 : BasePool := (.leaf ⟨((5795, -4598, 3686),
    (-5510, -6061, 1102), (2090, -3230, -7315)), 3, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0320 : BasePool := (.node gPool6p5_pool5_part_0318
    gPool6p5_pool5_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0321 : BasePool := (.leaf ⟨((-3325, -6878,
    3154), (-4750, 4579, 4978), (-5890, 190, -5795)), 4, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0322 : BasePool := (.leaf ⟨((3591, -6612, -3420),
    (4788, 4959, -4560), (5700, 0, 5985)), 0, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0323 : BasePool := (.node gPool6p5_pool5_part_0321
    gPool6p5_pool5_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0324 : BasePool := (.node gPool6p5_pool5_part_0320
    gPool6p5_pool5_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0325 : BasePool := (.leaf ⟨((5887, -5800,
    -116), (-1160, -1015, -8120), (5684, 5800, -1537)), 3, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0326 : BasePool := (.leaf ⟨((-5235, 270,
    -6390), (-1530, 7965, 1590), (6210, 2190, -4995)), 0, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0327 : BasePool := (.node gPool6p5_pool5_part_0325
    gPool6p5_pool5_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0328 : BasePool := (.leaf ⟨((2835,
    -2670, -7290), (7530, 2835, 1890), (1890, -7290, 3405)), 0, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0329 : BasePool := (.leaf ⟨((-4579,
    -4978, 4750), (190, -5795, -5890), (6878, -3154, 3325)), 2, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0330 : BasePool := (.node gPool6p5_pool5_part_0328
    gPool6p5_pool5_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0331 : BasePool := (.node gPool6p5_pool5_part_0327
    gPool6p5_pool5_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0332 : BasePool := (.node gPool6p5_pool5_part_0324
    gPool6p5_pool5_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0333 : BasePool := (.leaf ⟨((-3325, 6878, 3154), (4750,
    4579,
    -4978), (-5890, -190, -5795)), 2, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0334 : BasePool := (.leaf ⟨((-7315, 1330, 3610), (1330,
    -6403,
    5054), (3610, 5054, 5453)), 4, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0335 : BasePool := (.node gPool6p5_pool5_part_0333
    gPool6p5_pool5_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0336 : BasePool := (.leaf ⟨((-4617, -456, -6840), (-6840,
    855,
    4560), (456, 8208, -855)), 0, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0337 : BasePool := (.leaf ⟨((6815,
    3364, 3248), (4060, -7105, -1160), (2320, 2552, -7511)), 3, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0338 : BasePool := (.node gPool6p5_pool5_part_0336
    gPool6p5_pool5_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0339 : BasePool := (.node gPool6p5_pool5_part_0335
    gPool6p5_pool5_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0340 : BasePool := (.leaf ⟨((5715, -5370, 2610), (-5970,
    -5085, 2610), (-90, -3690, -7395)), 0, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0341 : BasePool := (.leaf ⟨((-1485, 6450, -4950), (7050,
    -1485, -4050), (-4050, -4950, -5235)), 0, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0342 : BasePool := (.node gPool6p5_pool5_part_0340
    gPool6p5_pool5_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0343 : BasePool := (.leaf ⟨((3405, -7290, -1890), (-1890,
    -2835, 7530), (-7290, -2670, -2835)), 0, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0344 : BasePool := (.leaf ⟨((8205, -90, 990), (990, 1485,
    -8070), (-90, 8130, 1485)), 0, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0345 : BasePool := (.node gPool6p5_pool5_part_0343
    gPool6p5_pool5_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0346 : BasePool := (.node gPool6p5_pool5_part_0342
    gPool6p5_pool5_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0347 : BasePool := (.node gPool6p5_pool5_part_0339
    gPool6p5_pool5_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0348 : BasePool := (.node gPool6p5_pool5_part_0332
    gPool6p5_pool5_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0349 : BasePool := (.leaf ⟨((6973, -3914, 2090), (3686,
    7277,
    1330), (-2470, -190, 7885)),
    2, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0350 : BasePool := (.leaf ⟨((5795, -4826, 3382), (-5510,
    -2755, 5510), (-2090, -6118, -5149)), 4,
    5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0351 : BasePool := (.node gPool6p5_pool5_part_0349
    gPool6p5_pool5_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0352 : BasePool := (.leaf ⟨((7511, 2320, 2552), (3248,
    -6815,
    -3364), (1160, 4060, -7105)), 3,
    3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0353 : BasePool := (.leaf ⟨((7875, 2250, 1110), (-1890,
    7725,
    -2250), (-1650, 1890, 7875)), 0, 0, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0354 : BasePool := (.node gPool6p5_pool5_part_0352
    gPool6p5_pool5_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0355 : BasePool := (.node gPool6p5_pool5_part_0351
    gPool6p5_pool5_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0356 : BasePool := (.leaf ⟨((6045, 5310, 1890), (-3510,
    5715,
    -4830), (-4410, 2730, 6435)),
    0, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0357 : BasePool := (.leaf ⟨((7395, 2610, 2610), (-3690,
    5085,
    5370), (90, -5970, 5715)), 0, 0, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0358 : BasePool := (.node gPool6p5_pool5_part_0356
    gPool6p5_pool5_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0359 : BasePool := (.leaf ⟨((-1485, 8130, -90), (-8070,
    -1485,
    -990), (-990, -90, 8205)), 0, 0, 20,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0360 : BasePool := (.leaf ⟨((-2755, 4826, 6118), (5510,
    5795,
    -2090), (-5510, 3382, -5149)), 2, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0361 : BasePool := (.node gPool6p5_pool5_part_0359
    gPool6p5_pool5_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0362 : BasePool := (.node gPool6p5_pool5_part_0358
    gPool6p5_pool5_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0363 : BasePool := (.node gPool6p5_pool5_part_0355
    gPool6p5_pool5_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0364 : BasePool := (.leaf ⟨((-5149, -5510, 3382), (6118,
    -2755, 4826), (-2090, 5510, 5795)),
    4, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0365 : BasePool := (.leaf ⟨((-4579, 190, -6878), (4978,
    5795,
    -3154), (4750, -5890, -3325)), 4, 3,
    0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0366 : BasePool := (.node gPool6p5_pool5_part_0364
    gPool6p5_pool5_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0367 : BasePool := (.leaf ⟨((-6045, -3510, -4410), (5310,
    -5715, -2730), (-1890, -4830, 6435)), 0,
    0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0368 : BasePool := (.leaf ⟨((-4365, 6990, -630), (1110,
    -45,
    -8190), (-6930, -4410, -915)), 0, 0, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0369 : BasePool := (.node gPool6p5_pool5_part_0367
    gPool6p5_pool5_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0370 : BasePool := (.node gPool6p5_pool5_part_0366
    gPool6p5_pool5_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0371 : BasePool := (.leaf ⟨((-4883, -6194, 2470), (-494,
    -2717, -7790), (6650, -4750,
    1235)), 1, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0372 : BasePool := (.leaf ⟨((-7315, 266, -3838), (-3610,
    -3325, 6650), (-1330, 7562,
    3059)), 1, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0373 : BasePool := (.node gPool6p5_pool5_part_0371
    gPool6p5_pool5_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0374 : BasePool := (.leaf ⟨((6061, 3230, -4598), (-1102,
    7315,
    3686), (5510, -2090,
    5795)), 3, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0375 : BasePool := (.leaf ⟨((-7885, 2470, -190), (-2090,
    -6973, -3914), (-1330, -3686,
    7277)), 3, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0376 : BasePool := (.node gPool6p5_pool5_part_0374
    gPool6p5_pool5_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0377 : BasePool := (.node gPool6p5_pool5_part_0373
    gPool6p5_pool5_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0378 : BasePool := (.node gPool6p5_pool5_part_0370
    gPool6p5_pool5_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0379 : BasePool := (.node gPool6p5_pool5_part_0363
    gPool6p5_pool5_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0380 : BasePool := (.node gPool6p5_pool5_part_0348
    gPool6p5_pool5_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0381 : BasePool := (.node gPool6p5_pool5_part_0317
    gPool6p5_pool5_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0382 : BasePool := (.leaf ⟨((-5795, -5890,
    -190), (3154, -3325, 6878), (-4978, 4750, 4579)), 4, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0383 : BasePool := (.leaf ⟨((-7315, -2090,
    -3230), (-2090, -3667, 7106), (-3230, 7106, 2717)), 4, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0384 : BasePool := (.node gPool6p5_pool5_part_0382
    gPool6p5_pool5_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0385 : BasePool := (.leaf ⟨((-5715,
    -5970, -90), (5370, -5085, -3690), (2610, -2610, 7395)), 0, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0386 : BasePool := (.leaf ⟨((6525, 2610,
    4350), (4950, -1725, -6390), (-1110, 7650, -2925)), 0, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0387 : BasePool := (.node gPool6p5_pool5_part_0385
    gPool6p5_pool5_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0388 : BasePool := (.node gPool6p5_pool5_part_0384
    gPool6p5_pool5_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0389 : BasePool := (.leaf ⟨((-5491, -1862, 5890), (-2470,
    7885, 190), (-5662, -1634, -5795)), 4, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0390 : BasePool := (.leaf ⟨((-3335, 580, -7540), (-7340,
    1735,
    3380), (1820, 8060, -185)), 2, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0391 : BasePool := (.node gPool6p5_pool5_part_0389
    gPool6p5_pool5_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0392 : BasePool := (.leaf ⟨((-5715, -90, 5970), (2610,
    7395,
    2610), (-5370, 3690, -5085)), 0, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0393 : BasePool := (.leaf ⟨((7395,
    -2610, -2610), (90, -5715, 5970), (-3690, -5370, -5085)), 0, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0394 : BasePool := (.node gPool6p5_pool5_part_0392
    gPool6p5_pool5_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0395 : BasePool := (.node gPool6p5_pool5_part_0391
    gPool6p5_pool5_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0396 : BasePool := (.node gPool6p5_pool5_part_0388
    gPool6p5_pool5_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0397 : BasePool := (.leaf ⟨((4365, -630, 6990), (-6930,
    915,
    4410), (-1110, -8190, -45)), 0, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0398 : BasePool := (.leaf ⟨((6435, 1890, -4830), (-4410,
    6045,
    -3510), (2730, 5310, 5715)), 0, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0399 : BasePool := (.node gPool6p5_pool5_part_0397
    gPool6p5_pool5_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0400 : BasePool := (.leaf ⟨((-3325, -4750, -5890), (1102,
    6061, -5510), (7486, -3002, -1805)), 1, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0401 : BasePool := (.leaf ⟨((3325, -266, 7562), (-3610,
    -7315,
    1330), (6650, -3838, -3059)), 2, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0402 : BasePool := (.node gPool6p5_pool5_part_0400
    gPool6p5_pool5_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0403 : BasePool := (.node gPool6p5_pool5_part_0399
    gPool6p5_pool5_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0404 : BasePool := (.leaf ⟨((-4865, 1780, -6440), (-4340,
    5215, 4720), (5080, 6160, -2135)), 1, 0,
    6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0405 : BasePool := (.leaf ⟨((-7615, 680, -3140), (-2360,
    -6665, 4280), (-2180, 4840, 6335)), 2, 0, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0406 : BasePool := (.node gPool6p5_pool5_part_0404
    gPool6p5_pool5_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0407 : BasePool := (.leaf ⟨((-3905, 1340, -7160), (-5060,
    5345, 3760), (5240, 6160, -1705)), 3, 0,
    7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0408 : BasePool := (.leaf ⟨((7395, -2610, -2610), (-2286,
    -7827, 1350), (-2898, -486, -7725)), 0, 4, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0409 : BasePool := (.node gPool6p5_pool5_part_0407
    gPool6p5_pool5_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0410 : BasePool := (.node gPool6p5_pool5_part_0406
    gPool6p5_pool5_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0411 : BasePool := (.node gPool6p5_pool5_part_0403
    gPool6p5_pool5_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0412 : BasePool := (.node gPool6p5_pool5_part_0396
    gPool6p5_pool5_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0413 : BasePool := (.leaf ⟨((6435, -2730, 4410), (4830,
    5715,
    -3510),
    (-1890, 5310, 6045)), 0, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0414 : BasePool := (.leaf ⟨((-5085, 6510, 270), (-3210,
    -2205,
    -7290),
    (-5670, -4590, 3885)), 0, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0415 : BasePool := (.node gPool6p5_pool5_part_0413
    gPool6p5_pool5_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0416 : BasePool := (.leaf ⟨((2835, -4890, 6030), (6510,
    4995,
    990),
    (-4230, 4410, 5565)), 0, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0417 : BasePool := (.leaf ⟨((3885, -5670, 4590), (270,
    -5085,
    -6510), (7290,
    3210, -2205)), 0, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0418 : BasePool := (.node gPool6p5_pool5_part_0416
    gPool6p5_pool5_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0419 : BasePool := (.node gPool6p5_pool5_part_0415
    gPool6p5_pool5_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0420 : BasePool := (.leaf ⟨((-435, 3870, 7290), (-7830,
    2115,
    -1590), (-2610, -6990, 3555)), 0, 0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0421 : BasePool := (.leaf ⟨((6525, -4350, 2610), (-1110,
    2925,
    7650), (-4950, -6390, 1725)), 0, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0422 : BasePool := (.node gPool6p5_pool5_part_0420
    gPool6p5_pool5_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0423 : BasePool := (.leaf ⟨((5085, -3210, 5670), (-6510,
    -2205, 4590), (-270, -7290, -3885)), 0, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0424 : BasePool := (.leaf ⟨((-5715, 2730, 5310), (4830,
    6435,
    1890), (-3510, 4410, -6045)), 0, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0425 : BasePool := (.node gPool6p5_pool5_part_0423
    gPool6p5_pool5_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0426 : BasePool := (.node gPool6p5_pool5_part_0422
    gPool6p5_pool5_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0427 : BasePool := (.node gPool6p5_pool5_part_0419
    gPool6p5_pool5_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0428 : BasePool := (.leaf ⟨((-7885, -874,
    2318), (2090, 1805, 7790), (-1330, 8018, -1501)), 1, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0429 : BasePool := (.leaf ⟨((1505, -7840, -2140),
    (-7040, -2345, 3640), (-4060, 1160, -7105)), 1, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0430 : BasePool := (.node gPool6p5_pool5_part_0428
    gPool6p5_pool5_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0431 : BasePool := (.leaf ⟨((4255, -5060,
    -4960), (4540, -2495, 6440), (-5440, -6040, 1495)), 2, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0432 : BasePool := (.leaf ⟨((-7865, 2020,
    -1540), (2540, 6215, -4820), (-20, -5060, -6535)), 2, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0433 : BasePool := (.node gPool6p5_pool5_part_0431
    gPool6p5_pool5_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0434 : BasePool := (.node gPool6p5_pool5_part_0430
    gPool6p5_pool5_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0435 : BasePool := (.leaf ⟨((8095, 1660, -160), (-1540,
    7745,
    2440), (640, -2360, 7895)), 2, 0, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0436 : BasePool := (.leaf ⟨((6335,
    -1160, 5180), (5080, -1015, -6440), (1540, 8120, -65)), 3, 0, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0437 : BasePool := (.node gPool6p5_pool5_part_0435
    gPool6p5_pool5_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0438 : BasePool := (.leaf ⟨((4865,
    -5960, -3020), (4120, -265, 7160), (-5260, -5720, 2815)), 4, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0439 : BasePool := (.leaf ⟨((-3745,
    -7340, 640), (-340, -545, -8240), (7360, -3760, -55)), 4, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0440 : BasePool := (.node gPool6p5_pool5_part_0438
    gPool6p5_pool5_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0441 : BasePool := (.node gPool6p5_pool5_part_0437
    gPool6p5_pool5_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0442 : BasePool := (.node gPool6p5_pool5_part_0434
    gPool6p5_pool5_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0443 : BasePool := (.node gPool6p5_pool5_part_0427
    gPool6p5_pool5_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0444 : BasePool := (.node gPool6p5_pool5_part_0412
    gPool6p5_pool5_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0445 : BasePool := (.leaf ⟨((3625, 7400, -640), (5800,
    -3265,
    -4900), (-4640, 1700, -6625)), 4, 0,
    17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0446 : BasePool := (.leaf ⟨((7155, -2190, 3510), (4014,
    5373,
    -4830), (-1002, 5886, 5715)), 0, 4, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0447 : BasePool := (.node gPool6p5_pool5_part_0445
    gPool6p5_pool5_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0448 : BasePool := (.leaf ⟨((-6579, -3378, -3690), (-4878,
    2979, 5970), (-1110, 6930, -4365)), 0, 4,
    10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0449 : BasePool := (.leaf ⟨((-3027, 7686, 270), (-4950,
    -1725,
    -6390), (-5886, -2502, 5235)), 0, 4, 19,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0450 : BasePool := (.node gPool6p5_pool5_part_0448
    gPool6p5_pool5_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0451 : BasePool := (.node gPool6p5_pool5_part_0447
    gPool6p5_pool5_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0452 : BasePool := (.leaf ⟨((-5139, 2502, -5970), (3702,
    7389,
    -90), (5310, -2730, -5715)),
    0, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0453 : BasePool := (.leaf ⟨((5235, 2502, 5886), (-6390,
    1725,
    4950), (270, -7686, 3027)), 0, 5,
    20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0454 : BasePool := (.node gPool6p5_pool5_part_0452
    gPool6p5_pool5_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0455 : BasePool := (.leaf ⟨((-7155, 4014, -1002), (2190,
    5373,
    5886), (3510, 4830, -5715)), 0,
    6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0456 : BasePool := (.leaf ⟨((7725, 1278, 2646), (-2610,
    -435,
    7830), (1350, -8154, -3)), 0, 6, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0457 : BasePool := (.node gPool6p5_pool5_part_0455
    gPool6p5_pool5_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0458 : BasePool := (.node gPool6p5_pool5_part_0454
    gPool6p5_pool5_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0459 : BasePool := (.node gPool6p5_pool5_part_0451
    gPool6p5_pool5_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0460 : BasePool := (.leaf ⟨((2115, -7914, -1098), (-7830,
    -1827, -1914), (1590,
    1530, -7965)), 0, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0461 : BasePool := (.leaf ⟨((-2835, 7530, -1890), (4230,
    -189,
    -7098), (-6510,
    -3402, -3789)), 0, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0462 : BasePool := (.node gPool6p5_pool5_part_0460
    gPool6p5_pool5_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0463 : BasePool := (.leaf ⟨((-4995, 2562, -6066), (-6210,
    -4365, 3270),
    (-2190, 6534, 4563)), 0, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0464 : BasePool := (.leaf ⟨((7155, -354, 4122), (2610,
    -6003,
    -5046), (3210,
    5670, -5085)), 0, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0465 : BasePool := (.node gPool6p5_pool5_part_0463
    gPool6p5_pool5_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0466 : BasePool := (.node gPool6p5_pool5_part_0462
    gPool6p5_pool5_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0467 : BasePool := (.leaf ⟨((-2925, -4350, 6390), (-1110,
    -6525,
    -4950), (7650, -2610, 1725)), 0, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0468 : BasePool := (.leaf ⟨((4995, -6510, -990), (4890,
    2835,
    6030),
    (-4410, -4230, 5565)), 0, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0469 : BasePool := (.node gPool6p5_pool5_part_0467
    gPool6p5_pool5_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0470 : BasePool := (.leaf ⟨((5085, -5370, -3690), (5970,
    5715,
    -90),
    (2610, -2610, 7395)), 0, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0471 : BasePool := (.leaf ⟨((7415, -3640, -280), (280, -65,
    8260), (-3640,
    -7420, 65)), 1, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0472 : BasePool := (.node gPool6p5_pool5_part_0470
    gPool6p5_pool5_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0473 : BasePool := (.node gPool6p5_pool5_part_0469
    gPool6p5_pool5_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0474 : BasePool := (.node gPool6p5_pool5_part_0466
    gPool6p5_pool5_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0475 : BasePool := (.node gPool6p5_pool5_part_0459
    gPool6p5_pool5_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0476 : BasePool := (.leaf ⟨((2615, -6880, -3760),
    (-7840, -2335, -1180), (-80, 3940, -7265)), 1, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0477 : BasePool := (.leaf ⟨((5215, 6160, 1780), (4720,
    -2135, -6440), (-4340, 5080, -4865)), 1, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0478 : BasePool := (.node gPool6p5_pool5_part_0476
    gPool6p5_pool5_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0479 : BasePool := (.leaf ⟨((4025, -6100, -3860),
    (6500, 4985, -1100), (3140, -2500, 7225)), 2, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0480 : BasePool := (.leaf ⟨((-5695, -5860, 1240),
    (-5660, 4705, -3760), (1960, -3440, -7255)), 2, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0481 : BasePool := (.node gPool6p5_pool5_part_0479
    gPool6p5_pool5_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0482 : BasePool := (.node gPool6p5_pool5_part_0478
    gPool6p5_pool5_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0483 : BasePool := (.leaf ⟨((-5975,
    -4400, -3640), (5200, -2015, -6100), (2360, -6700, 4225)), 2, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0484 : BasePool := (.leaf ⟨((-1985,
    7900, 1400), (-3100, 575, -7640), (-7400, -2360, 2825)), 2, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0485 : BasePool := (.node gPool6p5_pool5_part_0483
    gPool6p5_pool5_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0486 : BasePool := (.leaf ⟨((-4105, -7160, 440), (-6440,
    3455,
    -3860), (3160, -2260, -7295)), 3, 0, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0487 : BasePool := (.leaf ⟨((-8135, -1420, 340), (-860,
    6215,
    5380), (-1180, 5260, -6265)), 3, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0488 : BasePool := (.node gPool6p5_pool5_part_0486
    gPool6p5_pool5_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0489 : BasePool := (.node gPool6p5_pool5_part_0485
    gPool6p5_pool5_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0490 : BasePool := (.node gPool6p5_pool5_part_0482
    gPool6p5_pool5_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0491 : BasePool := (.leaf ⟨((6215, 1420, -5260), (-860,
    8135,
    1180), (5380, -340, 6265)), 3, 0, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0492 : BasePool := (.leaf ⟨((6535, -1540, 4820), (-20,
    7865,
    2540), (-5060, -2020, 6215)), 4, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0493 : BasePool := (.node gPool6p5_pool5_part_0491
    gPool6p5_pool5_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0494 : BasePool := (.leaf ⟨((-6905, 1340, 4340), (-4460,
    -505,
    -6940), (-860, -8140, 1145)), 4, 0, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0495 : BasePool := (.leaf ⟨((2615, -6320, -4640), (-7760,
    -2785, -580), (-1120, 4540, -6815)), 4, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0496 : BasePool := (.node gPool6p5_pool5_part_0494
    gPool6p5_pool5_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0497 : BasePool := (.node gPool6p5_pool5_part_0493
    gPool6p5_pool5_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0498 : BasePool := (.leaf ⟨((4865, -1160, 6580), (6680,
    1015,
    -4760), (-140, 8120, 1535)), 4, 0, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0499 : BasePool := (.leaf ⟨((6215, 1420, 5260), (-860,
    8135,
    -1180), (-5380, 340, 6265)), 4, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0500 : BasePool := (.node gPool6p5_pool5_part_0498
    gPool6p5_pool5_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0501 : BasePool := (.leaf ⟨((-5345, -6160, 1340), (3760,
    -1705, 7160), (-5060, 5240, 3905)), 4, 0, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0502 : BasePool := (.leaf ⟨((7533, -3006, -1590), (-2670,
    -2835, -7290), (2106, 7158, -3555)), 0, 1, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0503 : BasePool := (.node gPool6p5_pool5_part_0501
    gPool6p5_pool5_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0504 : BasePool := (.node gPool6p5_pool5_part_0500
    gPool6p5_pool5_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0505 : BasePool := (.node gPool6p5_pool5_part_0497
    gPool6p5_pool5_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0506 : BasePool := (.node gPool6p5_pool5_part_0490
    gPool6p5_pool5_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0507 : BasePool := (.node gPool6p5_pool5_part_0475
    gPool6p5_pool5_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0508 : BasePool := (.node gPool6p5_pool5_part_0444
    gPool6p5_pool5_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0509 : BasePool := (.node gPool6p5_pool5_part_0381
    gPool6p5_pool5_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p5_pool5_part_0510 : BasePool := (.node gPool6p5_pool5_part_0254
    gPool6p5_pool5_part_0509)

/-- Generated certificate root. -/
noncomputable def pool5 : BasePool := gPool6p5_pool5_part_0510

theorem pool5_ok : poolValid 19 29 dirs19 dirs29 pool5 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
