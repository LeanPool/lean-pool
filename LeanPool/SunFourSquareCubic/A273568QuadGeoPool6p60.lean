/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p60 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool60` for the quad geo pool6p60 case. -/
noncomputable abbrev gPool6p60_pool60Part0000 : BasePool := (.leaf ⟨((6047, -4196, -3760), (-3196,
    -7097, 2780), (-4640, -580, -6815)), 3, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0001 : BasePool := (.leaf ⟨((7615, 3140, -680), (-580,
    -377,
    -8236), (-3160, 7636, -127)), 3, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0002 : BasePool := (.node gPool6p60_pool60Part0000
    gPool6p60_pool60Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0003 : BasePool := (.leaf ⟨((-4865, 5960, -3020), (-6680,
    -4417, 2044), (-140, 3644, 7417)), 3, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0004 : BasePool := (.leaf ⟨((-6665, 680, 4840), (4840,
    2057,
    6376), (-680, 7976, -2057)), 3, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0005 : BasePool := (.node gPool6p60_pool60Part0003
    gPool6p60_pool60Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0006 : BasePool := (.node gPool6p60_pool60Part0002
    gPool6p60_pool60Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0007 : BasePool := (.leaf ⟨((-6215, 4820, -2540),
    (1420, 5153, 6304), (5260, 4304, -4703)), 3, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0008 : BasePool := (.leaf ⟨((1535, -8120, 140), (8120,
    1537, 116), (-140, 116, 8263)), 3, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0009 : BasePool := (.node gPool6p60_pool60Part0007
    gPool6p60_pool60Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0010 : BasePool := (.leaf ⟨((5545, -4456, -4208), (4840,
    6665, -680), (3760, -2008, 7081)), 3, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0011 : BasePool := (.leaf ⟨((3265, 1700, -7400), (1700,
    7687,
    2516), (7400, -2516, 2687)), 3, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0012 : BasePool := (.node gPool6p60_pool60Part0010
    gPool6p60_pool60Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0013 : BasePool := (.node gPool6p60_pool60Part0009
    gPool6p60_pool60Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0014 : BasePool := (.node gPool6p60_pool60Part0006
    gPool6p60_pool60Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0015 : BasePool := (.leaf ⟨((-575, 7064,
    4252), (2360, 4225, -6700), (-7900, 748, -2311)), 3, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0016 : BasePool := (.leaf ⟨((-3385, 5524, 5132),
    (7540, 2465, 2320), (20, 5632, -6049)), 3, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0017 : BasePool := (.node gPool6p60_pool60Part0015
    gPool6p60_pool60Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0018 : BasePool := (.leaf ⟨((4735, 4760, -4820),
    (-5800, 5887, 116), (3500, 3316, 6713)), 3, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0019 : BasePool := (.leaf ⟨((65, 4732, 6776), (-7420,
    -2951, 2132), (3640, -6100, 4225)), 3, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0020 : BasePool := (.node gPool6p60_pool60Part0018
    gPool6p60_pool60Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0021 : BasePool := (.node gPool6p60_pool60Part0017
    gPool6p60_pool60Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0022 : BasePool := (.leaf ⟨((-1985, 7400,
    3100), (5480, 3583, -5044), (-5860, 844, -5767)), 3, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0023 : BasePool := (.leaf ⟨((-2975, 4508, 6256),
    (2300, 6919, -3892), (-7360, 340, -3745)), 3, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0024 : BasePool := (.node gPool6p60_pool60Part0022
    gPool6p60_pool60Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0025 : BasePool := (.leaf ⟨((-185, -8212, 916),
    (4780, 641, 6712), (-6740, 680, 4735)), 3, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0026 : BasePool := (.leaf ⟨((7175, 3364, 2348), (2140,
    -7105, 3640), (3500, -2552, -7039)), 3, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0027 : BasePool := (.node gPool6p60_pool60Part0025
    gPool6p60_pool60Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0028 : BasePool := (.node gPool6p60_pool60Part0024
    gPool6p60_pool60Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0029 : BasePool := (.node gPool6p60_pool60Part0021
    gPool6p60_pool60Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0030 : BasePool := (.node gPool6p60_pool60Part0014
    gPool6p60_pool60Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0031 : BasePool := (.leaf ⟨((3335, -6380, -4060), (1460,
    4897, -6496), (7420, 1904, 3103)), 3, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0032 : BasePool := (.leaf ⟨((4255, -1072, -7004), (5440,
    5729, 2428), (4540, -5860, 3655)), 3, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0033 : BasePool := (.node gPool6p60_pool60Part0031
    gPool6p60_pool60Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0034 : BasePool := (.leaf ⟨((-6985, -4400, -400), (3760,
    -6313, 3784), (-2320, 3016, 7337)), 3, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0035 : BasePool := (.leaf ⟨((7295, 2668, -2824), (-2260,
    7801, 1532), (3160, -580, 7615)), 3, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0036 : BasePool := (.node gPool6p60_pool60Part0034
    gPool6p60_pool60Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0037 : BasePool := (.node gPool6p60_pool60Part0033
    gPool6p60_pool60Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0038 : BasePool := (.leaf ⟨((-6215, -4924, 2332), (5060,
    -3905, 5240), (-2020, 5368, 5951)), 3, 6, 19,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0039 : BasePool := (.leaf ⟨((-3103, 6496, 4060), (-7504,
    -1697, -3020), (-1540, -4820, 6535)), 4, 1, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0040 : BasePool := (.node gPool6p60_pool60Part0038
    gPool6p60_pool60Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0041 : BasePool := (.leaf ⟨((-3137, -316, 7640), (2684,
    7687, 1420), (-7160, 3020, -2815)), 4, 1, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0042 : BasePool := (.leaf ⟨((1609, -4288, -6880), (8000,
    1975, 640), (1312, -6784, 4535)), 4, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0043 : BasePool := (.node gPool6p60_pool60Part0041
    gPool6p60_pool60Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0044 : BasePool := (.node gPool6p60_pool60Part0040
    gPool6p60_pool60Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0045 : BasePool := (.node gPool6p60_pool60Part0037
    gPool6p60_pool60Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0046 : BasePool := (.leaf ⟨((-1865, 7280, 3440), (7952,
    1111, 1960), (1264, 3752, -7255)),
    4, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0047 : BasePool := (.leaf ⟨((-6313, -4784, -2360),
    (-3184,
    6313, -4280), (4280, -2360, -6665)), 4,
    1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0048 : BasePool := (.node gPool6p60_pool60Part0046
    gPool6p60_pool60Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0049 : BasePool := (.leaf ⟨((8233, -256, 680), (256,
    -6217,
    -5440), (680, 5440, -6185)), 4,
    1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0050 : BasePool := (.leaf ⟨((-3671, 272, 7400), (5200,
    5975,
    2360), (-5272, 5704, -2825)), 4, 1, 14,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0051 : BasePool := (.node gPool6p60_pool60Part0049
    gPool6p60_pool60Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0052 : BasePool := (.node gPool6p60_pool60Part0048
    gPool6p60_pool60Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0053 : BasePool := (.leaf ⟨((1343, -7976, -1700), (2024,
    -1343, 7900), (-7900, -1700,
    1735)), 4, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0054 : BasePool := (.leaf ⟨((-7417, 2044, -3020), (3644,
    4417, -5960), (140, -6680,
    -4865)), 4, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0055 : BasePool := (.node gPool6p60_pool60Part0053
    gPool6p60_pool60Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0056 : BasePool := (.leaf ⟨((-4103, 5996, -3940), (6796,
    4703, 80), (2300, -3200,
    -7265)), 4, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0057 : BasePool := (.leaf ⟨((-8233, 640, -344), (640,
    4535,
    -6880), (-344, -6880, -4567)),
    4, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0058 : BasePool := (.node gPool6p60_pool60Part0056
    gPool6p60_pool60Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0059 : BasePool := (.node gPool6p60_pool60Part0055
    gPool6p60_pool60Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0060 : BasePool := (.node gPool6p60_pool60Part0052
    gPool6p60_pool60Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0061 : BasePool := (.node gPool6p60_pool60Part0045
    gPool6p60_pool60Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0062 : BasePool := (.node gPool6p60_pool60Part0030
    gPool6p60_pool60Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0063 : BasePool := (.leaf ⟨((-3103, 4060, 6496), (1540,
    -6535, 4820), (7504, 3020, 1697)), 4, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0064 : BasePool := (.leaf ⟨((1609, -6880, -4288), (1312,
    4535,
    -6784), (8000, 640, 1975)), 4, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0065 : BasePool := (.node gPool6p60_pool60Part0063
    gPool6p60_pool60Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0066 : BasePool := (.leaf ⟨((8095, -640, -1540), (-1424,
    -6625,
    -4732), (-868, 4900, -6599)), 4, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0067 : BasePool := (.leaf ⟨((3137, -7640, 316), (7160,
    2815,
    -3020),
    (2684, 1420, 7687)), 4, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0068 : BasePool := (.node gPool6p60_pool60Part0066
    gPool6p60_pool60Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0069 : BasePool := (.node gPool6p60_pool60Part0065
    gPool6p60_pool60Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0070 : BasePool := (.leaf ⟨((-1985, -4060, 6920), (-3556,
    -5945, -4508), (7192, -4060, -319)), 4, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0071 : BasePool := (.leaf ⟨((4417, 1400, -6844), (6920,
    -1985,
    4060), (-956, -7900, -2233)), 4, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0072 : BasePool := (.node gPool6p60_pool60Part0070
    gPool6p60_pool60Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0073 : BasePool := (.leaf ⟨((-7721, -1120, -2728), (2272,
    2615, -7504), (1880, -7760, -2135)), 4, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0074 : BasePool := (.leaf ⟨((-5951, -2020, -5368), (2332,
    6215, -4924), (5240, -5060, -3905)), 4, 2, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0075 : BasePool := (.node gPool6p60_pool60Part0073
    gPool6p60_pool60Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0076 : BasePool := (.node gPool6p60_pool60Part0072
    gPool6p60_pool60Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0077 : BasePool := (.node gPool6p60_pool60Part0069
    gPool6p60_pool60Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0078 : BasePool := (.leaf ⟨((-3193,
    4540, 6124), (-5860, 2785, -5120), (-4876, -6320, 2143)), 4, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0079 : BasePool := (.leaf ⟨((5417, -5960,
    -1856), (4280, 5335, -4640), (4544, 2080, 6583)), 4, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0080 : BasePool := (.node gPool6p60_pool60Part0078
    gPool6p60_pool60Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0081 : BasePool := (.leaf ⟨((7039, -3640,
    2348), (2552, 7105, 3364), (-3500, -2140, 7175)), 4, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0082 : BasePool := (.leaf ⟨((-3071, 3080, 7028),
    (-6328, 3265, -4196), (-4340, -6940, 1145)), 4, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0083 : BasePool := (.node gPool6p60_pool60Part0081
    gPool6p60_pool60Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0084 : BasePool := (.node gPool6p60_pool60Part0080
    gPool6p60_pool60Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0085 : BasePool := (.leaf ⟨((-8105,
    -1240, 1040), (-1576, 7255, -3632), (-368, -3760, -7351)), 4, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0086 : BasePool := (.leaf ⟨((-319,
    4060, 7192), (4508, -5945, 3556), (6920, 4060, -1985)), 4, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0087 : BasePool := (.node gPool6p60_pool60Part0085
    gPool6p60_pool60Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0088 : BasePool := (.leaf ⟨((7351,
    1040, 3632), (-368, 8105, -1576), (-3760, 1240, 7255)), 4, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0089 : BasePool := (.leaf ⟨((-3497, 6896,
    -2920), (5104, 4553, 4640), (5480, 160, -6185)), 4, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0090 : BasePool := (.node gPool6p60_pool60Part0088
    gPool6p60_pool60Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0091 : BasePool := (.node gPool6p60_pool60Part0087
    gPool6p60_pool60Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0092 : BasePool := (.node gPool6p60_pool60Part0084
    gPool6p60_pool60Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0093 : BasePool := (.node gPool6p60_pool60Part0077
    gPool6p60_pool60Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0094 : BasePool := (.leaf ⟨((5303, 496, -6320), (5104,
    4553,
    4640), (3760, -6880, 2615)), 4, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0095 : BasePool := (.leaf ⟨((-3385, -20, 7540), (5132,
    6049,
    2320), (-5524, 5632, -2465)), 4, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0096 : BasePool := (.node gPool6p60_pool60Part0094
    gPool6p60_pool60Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0097 : BasePool := (.leaf ⟨((-3193, 6124, 4540), (4876,
    -2143, 6320), (5860, 5120, -2785)), 4, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0098 : BasePool := (.leaf ⟨((-5417, 1856, 5960), (4544,
    6583, 2080), (-4280, 4640, -5335)), 4, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0099 : BasePool := (.node gPool6p60_pool60Part0097
    gPool6p60_pool60Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0100 : BasePool := (.node gPool6p60_pool60Part0096
    gPool6p60_pool60Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0101 : BasePool := (.leaf ⟨((7039, 2348, -3640), (3500,
    -7175, 2140), (-2552, -3364, -7105)), 4, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0102 : BasePool := (.leaf ⟨((-319, 7192, 4060), (6920,
    -1985, 4060), (4508, 3556, -5945)), 4, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0103 : BasePool := (.node gPool6p60_pool60Part0101
    gPool6p60_pool60Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0104 : BasePool := (.leaf ⟨((-6335, 4988, -1816), (-5180,
    -5191, 3812), (1160, 4060, 7105)), 4, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0105 : BasePool := (.leaf ⟨((-6665, -4840, 680), (680,
    -2057, -7976), (4840, -6376, 2057)), 4, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0106 : BasePool := (.node gPool6p60_pool60Part0104
    gPool6p60_pool60Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0107 : BasePool := (.node gPool6p60_pool60Part0103
    gPool6p60_pool60Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0108 : BasePool := (.node gPool6p60_pool60Part0100
    gPool6p60_pool60Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0109 : BasePool := (.leaf ⟨((-7255, 1576, -3632), (1240,
    8105, 1040), (3760, 368, -7351)), 4, 5, 6,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0110 : BasePool := (.leaf ⟨((2815, 776, -7732), (-7160,
    3455, -2260), (3020, 7468, 1849)), 4, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0111 : BasePool := (.node gPool6p60_pool60Part0109
    gPool6p60_pool60Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0112 : BasePool := (.leaf ⟨((-6185, 5480, -160), (2920,
    3497, 6896), (4640, 5104, -4553)), 4, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0113 : BasePool := (.leaf ⟨((7615, 1532, -2824), (-580,
    7801, 2668), (3160, -2260, 7295)), 4, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0114 : BasePool := (.node gPool6p60_pool60Part0112
    gPool6p60_pool60Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0115 : BasePool := (.node gPool6p60_pool60Part0111
    gPool6p60_pool60Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0116 : BasePool := (.leaf ⟨((-2785, 7120, -3140), (3520,
    4127, 6236), (6940, 764, -4423)), 4, 5,
    12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0117 : BasePool := (.leaf ⟨((-7585, -2540, 2080), (-1420,
    -2183, -7844), (2960, -7556, 1567)), 4, 5, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0118 : BasePool := (.node gPool6p60_pool60Part0116
    gPool6p60_pool60Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0119 : BasePool := (.leaf ⟨((-2785, -3812, 6784), (-6980,
    4409, -388), (-3440, -5860, -4705)), 4, 5,
    14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0120 : BasePool := (.leaf ⟨((1985, -7160, -3620), (7400,
    193, 3676), (-3100, -4124, 6457)), 4, 6, 3,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0121 : BasePool := (.node gPool6p60_pool60Part0119
    gPool6p60_pool60Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0122 : BasePool := (.node gPool6p60_pool60Part0118
    gPool6p60_pool60Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0123 : BasePool := (.node gPool6p60_pool60Part0115
    gPool6p60_pool60Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0124 : BasePool := (.node gPool6p60_pool60Part0108
    gPool6p60_pool60Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0125 : BasePool := (.node gPool6p60_pool60Part0093
    gPool6p60_pool60Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0126 : BasePool := (.node gPool6p60_pool60Part0062
    gPool6p60_pool60Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0127 : BasePool := (.leaf ⟨((7865, 2020, 1540), (-1540,
    7777, -2336), (-2020, 1936, 7777)), 4, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0128 : BasePool := (.leaf ⟨((6335, 1816, -4988), (1160,
    7105,
    4060), (5180, -3812, 5191)), 4, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0129 : BasePool := (.node gPool6p60_pool60Part0127
    gPool6p60_pool60Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0130 : BasePool := (.leaf ⟨((7255, 3632, -1576), (3760,
    -7351,
    368), (-1240, -1040, -8105)), 4, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0131 : BasePool := (.leaf ⟨((7615, -2824, 1532), (3160,
    7295, -2260),
    (-580, 2668, 7801)), 4, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0132 : BasePool := (.node gPool6p60_pool60Part0130
    gPool6p60_pool60Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0133 : BasePool := (.node gPool6p60_pool60Part0129
    gPool6p60_pool60Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0134 : BasePool := (.leaf ⟨((-7585, 2080, -2540), (2960,
    1567, -7556), (-1420, -7844, -2183)), 4, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0135 : BasePool := (.leaf ⟨((-2785, 6784, -3812), (-3440,
    -4705, -5860), (-6980, -388, 4409)), 4, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0136 : BasePool := (.node gPool6p60_pool60Part0134
    gPool6p60_pool60Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0137 : BasePool := (.leaf ⟨((2755, -5510, -5510),
    (7714, 2755, 1102), (1102, -5510, 6061)), 1, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0138 : BasePool := (.leaf ⟨((-6815, 4640, 580), (2320,
    2465, 7540), (4060, 6380, -3335)), 3, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0139 : BasePool := (.node gPool6p60_pool60Part0137
    gPool6p60_pool60Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0140 : BasePool := (.node gPool6p60_pool60Part0136
    gPool6p60_pool60Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0141 : BasePool := (.node gPool6p60_pool60Part0133
    gPool6p60_pool60Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0142 : BasePool := (.leaf ⟨((-6525,
    4350, -2610), (-5046, -6003, 2610), (-522, 3654, 7395)), 0, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0143 : BasePool := (.leaf ⟨((2755, 5510,
    5510), (-7790, 1805, 2090), (190, -5890, 5795)), 4, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0144 : BasePool := (.node gPool6p60_pool60Part0142
    gPool6p60_pool60Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0145 : BasePool := (.leaf ⟨((-3135, 3420,
    6840), (-7524, -57, -3420), (-1368, -7524, 3135)), 0, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0146 : BasePool := (.leaf ⟨((-1015, 5800, 5800),
    (8120, 1537, -116), (-1160, 5684, -5887)), 4, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0147 : BasePool := (.node gPool6p60_pool60Part0145
    gPool6p60_pool60Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0148 : BasePool := (.node gPool6p60_pool60Part0144
    gPool6p60_pool60Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0149 : BasePool := (.leaf ⟨((7885, 1862,
    -1634), (2470, -5491, 5662), (190, -5890, -5795)), 3, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0150 : BasePool := (.leaf ⟨((931, 2090, -7942),
    (-7942, -1805, -1406), (-2090, 7790, 1805)), 4, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0151 : BasePool := (.node gPool6p60_pool60Part0149
    gPool6p60_pool60Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0152 : BasePool := (.leaf ⟨((7885, 190,
    -2470), (-1634, -5795, -5662), (-1862, 5890, -5491)), 2, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0153 : BasePool := (.leaf ⟨((931, -7942,
    -2090), (-2090, 1805, -7790), (7942, 1406, -1805)), 3, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0154 : BasePool := (.node gPool6p60_pool60Part0152
    gPool6p60_pool60Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0155 : BasePool := (.node gPool6p60_pool60Part0151
    gPool6p60_pool60Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0156 : BasePool := (.node gPool6p60_pool60Part0148
    gPool6p60_pool60Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0157 : BasePool := (.node gPool6p60_pool60Part0141
    gPool6p60_pool60Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0158 : BasePool := (.leaf ⟨((6525, -4350, 2610), (4890,
    6525, -1350), (-1350, 2610, 7725)), 0, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0159 : BasePool := (.leaf ⟨((-3555, -7290, -1590), (2610,
    435, -7830), (6990, -3870, 2115)), 0, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0160 : BasePool := (.node gPool6p60_pool60Part0158
    gPool6p60_pool60Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0161 : BasePool := (.leaf ⟨((1505, 1040, -8060), (-1040,
    -8105, -1240), (-8060, 1240, -1345)), 2, 0, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0162 : BasePool := (.leaf ⟨((-65, -8120, -1540), (6440,
    -1015, 5080), (-5180, -1160, 6335)), 2, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0163 : BasePool := (.node gPool6p60_pool60Part0161
    gPool6p60_pool60Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0164 : BasePool := (.node gPool6p60_pool60Part0160
    gPool6p60_pool60Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0165 : BasePool := (.leaf ⟨((6185, -2920, -4640), (3160,
    7615, -580), (4480, -1340, 6815)), 2, 0,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0166 : BasePool := (.leaf ⟨((-185, -8260, -220), (-1420,
    -185, 8140), (-8140, 220, -1415)), 4, 0, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0167 : BasePool := (.node gPool6p60_pool60Part0165
    gPool6p60_pool60Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0168 : BasePool := (.leaf ⟨((7945, 1160, -1960), (1960,
    -7105, 3740), (-1160, -4060, -7105)), 4, 0,
    4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0169 : BasePool := (.leaf ⟨((-3905, 7160, 1340), (-5240,
    -1705, -6160), (-5060, -3760, 5345)), 4, 0, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0170 : BasePool := (.node gPool6p60_pool60Part0168
    gPool6p60_pool60Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0171 : BasePool := (.node gPool6p60_pool60Part0167
    gPool6p60_pool60Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0172 : BasePool := (.node gPool6p60_pool60Part0164
    gPool6p60_pool60Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0173 : BasePool := (.leaf ⟨((4851, 6618, -990), (1782,
    -99,
    8070), (6450, -4950,
    -1485)), 0, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0174 : BasePool := (.leaf ⟨((-3501, -4518, 5970), (7482,
    -2349, 2610), (270, 6510, 5085)),
    0, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0175 : BasePool := (.node gPool6p60_pool60Part0173
    gPool6p60_pool60Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0176 : BasePool := (.leaf ⟨((-2835, -4230, -6510), (-294,
    -6867, 4590), (-7758, 1806,
    2205)), 0, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0177 : BasePool := (.leaf ⟨((-4749, 6210, -2682), (4050,
    5235, 4950), (5418, 1530, -6051)),
    0, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0178 : BasePool := (.node gPool6p60_pool60Part0176
    gPool6p60_pool60Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0179 : BasePool := (.node gPool6p60_pool60Part0175
    gPool6p60_pool60Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0180 : BasePool := (.leaf ⟨((-5715, -1134, 5862), (5970,
    -963, 5634), (-90, 8130,
    1485)), 0, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0181 : BasePool := (.leaf ⟨((-185, -1820, -8060), (7540,
    -3335, 580), (-3380, -7340,
    1735)), 1, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0182 : BasePool := (.node gPool6p60_pool60Part0180
    gPool6p60_pool60Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0183 : BasePool := (.leaf ⟨((-7735, 2720, 1040), (1760,
    2015, 7820), (2320, 7540,
    -2465)), 1, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0184 : BasePool := (.leaf ⟨((4865, -6220, -2440), (1460,
    3935, -7120), (6520, 3760,
    3415)), 1, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0185 : BasePool := (.node gPool6p60_pool60Part0183
    gPool6p60_pool60Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0186 : BasePool := (.node gPool6p60_pool60Part0182
    gPool6p60_pool60Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0187 : BasePool := (.node gPool6p60_pool60Part0179
    gPool6p60_pool60Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0188 : BasePool := (.node gPool6p60_pool60Part0172
    gPool6p60_pool60Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0189 : BasePool := (.node gPool6p60_pool60Part0157
    gPool6p60_pool60Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0190 : BasePool := (.leaf ⟨((4865, -2440, -6220),
    (6520, 3415, 3760), (1460, -7120, 3935)), 1, 0, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0191 : BasePool := (.leaf ⟨((-2425, -7900, -140),
    (-5300, 1735, -6100), (5860, -1700, -5575)), 2, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0192 : BasePool := (.node gPool6p60_pool60Part0190
    gPool6p60_pool60Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0193 : BasePool := (.leaf ⟨((3655, 2260,
    -7060), (-4540, 6905, -140), (5860, 3940, 4295)), 2, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0194 : BasePool := (.leaf ⟨((3335, -4060,
    -6380), (5620, -3335, 5060), (-5060, -6380, 1415)), 2, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0195 : BasePool := (.node gPool6p60_pool60Part0193
    gPool6p60_pool60Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0196 : BasePool := (.node gPool6p60_pool60Part0192
    gPool6p60_pool60Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0197 : BasePool := (.leaf ⟨((6625, -4900, 640), (-1700,
    -3265, -7400), (4640, 5800, -3625)), 3, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0198 : BasePool := (.leaf ⟨((-5575, 5860, 1700), (-140,
    -2425, 7900), (6100, 5300, 1735)), 3, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0199 : BasePool := (.node gPool6p60_pool60Part0197
    gPool6p60_pool60Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0200 : BasePool := (.leaf ⟨((-55, 640, 8240), (7360,
    -3745,
    340), (3760, 7340, -545)), 3, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0201 : BasePool := (.leaf ⟨((-6535,
    4780, -1660), (4060, 3335, -6380), (-3020, -5860, -4985)), 3, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0202 : BasePool := (.node gPool6p60_pool60Part0200
    gPool6p60_pool60Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0203 : BasePool := (.node gPool6p60_pool60Part0199
    gPool6p60_pool60Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0204 : BasePool := (.node gPool6p60_pool60Part0196
    gPool6p60_pool60Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0205 : BasePool := (.leaf ⟨((-7865, 20, 2540), (1540,
    -6535,
    4820), (2020, 5060, 6215)), 4, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0206 : BasePool := (.leaf ⟨((7865, -2540, -20), (-2020,
    -6215, -5060), (1540, 4820, -6535)), 4, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0207 : BasePool := (.node gPool6p60_pool60Part0205
    gPool6p60_pool60Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0208 : BasePool := (.leaf ⟨((3935, 6220, 3760), (1460,
    -4865, 6520), (7120, -2440, -3415)), 4, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0209 : BasePool := (.leaf ⟨((861, -2502, 7830), (3798,
    -6861, -2610), (7290, 3870, 435)), 0, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0210 : BasePool := (.node gPool6p60_pool60Part0208
    gPool6p60_pool60Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0211 : BasePool := (.node gPool6p60_pool60Part0207
    gPool6p60_pool60Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0212 : BasePool := (.leaf ⟨((1485, -7470, 3210), (2946,
    -2547, -7290), (7578, 2454, 2205)), 0, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0213 : BasePool := (.leaf ⟨((4323, -5886, -3870), (1890,
    -3405, 7290), (-6786, -4698, -435)), 0, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0214 : BasePool := (.node gPool6p60_pool60Part0212
    gPool6p60_pool60Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0215 : BasePool := (.leaf ⟨((333, 7794, -2730), (5970,
    -2115, -5310), (-5706, -1758, -5715)), 0, 1, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0216 : BasePool := (.leaf ⟨((-1731, -4158, 6930), (4158,
    5619, 4410), (-6930, 4410, 915)), 0, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0217 : BasePool := (.node gPool6p60_pool60Part0215
    gPool6p60_pool60Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0218 : BasePool := (.node gPool6p60_pool60Part0214
    gPool6p60_pool60Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0219 : BasePool := (.node gPool6p60_pool60Part0211
    gPool6p60_pool60Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0220 : BasePool := (.node gPool6p60_pool60Part0204
    gPool6p60_pool60Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0221 : BasePool := (.leaf ⟨((-861, -7830, 2502), (-7290,
    -435, -3870), (3798, -2610,
    -6861)), 0, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0222 : BasePool := (.leaf ⟨((-5235, -6390, 270), (2502,
    -1725, 7686), (-5886, 4950, 3027)),
    0, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0223 : BasePool := (.node gPool6p60_pool60Part0221
    gPool6p60_pool60Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0224 : BasePool := (.leaf ⟨((-1731, 6930, -4158), (-6930,
    915, 4410), (4158, 4410, 5619)),
    0, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0225 : BasePool := (.leaf ⟨((45, 5802, 5886), (-4410,
    4995,
    -4890), (-6990, -3114, 3123)), 0, 5,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0226 : BasePool := (.node gPool6p60_pool60Part0224
    gPool6p60_pool60Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0227 : BasePool := (.node gPool6p60_pool60Part0223
    gPool6p60_pool60Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0228 : BasePool := (.leaf ⟨((4995, -3654, 5478), (-1590,
    6003, 5454), (-6390, -4350,
    2925)), 0, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0229 : BasePool := (.leaf ⟨((2115, 7962, 666), (7290,
    -2205,
    3210), (3270, -234, -7587)),
    0, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0230 : BasePool := (.node gPool6p60_pool60Part0228
    gPool6p60_pool60Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0231 : BasePool := (.leaf ⟨((-2115, -666, -7962), (3270,
    -7587, -234), (-7290, -3210,
    2205)), 0, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0232 : BasePool := (.leaf ⟨((-5715, 2730, 5310), (-90,
    -7389, 3702), (5970, 2502, 5139)),
    0, 6, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0233 : BasePool := (.node gPool6p60_pool60Part0231
    gPool6p60_pool60Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0234 : BasePool := (.node gPool6p60_pool60Part0230
    gPool6p60_pool60Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0235 : BasePool := (.node gPool6p60_pool60Part0227
    gPool6p60_pool60Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0236 : BasePool := (.leaf ⟨((5335, 6208, 1144), (-3520,
    4169, -6208),
    (-5240, 3520, 5335)), 1, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0237 : BasePool := (.leaf ⟨((4225, -6572, -2696), (6700,
    4729, -1028), (2360,
    -1660, 7745)), 1, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0238 : BasePool := (.node gPool6p60_pool60Part0236
    gPool6p60_pool60Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0239 : BasePool := (.leaf ⟨((-4705, 2624, -6268), (3760,
    -5345, -5060),
    (-5660, -5732, 1849)), 1, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0240 : BasePool := (.leaf ⟨((55, 4432, 6976), (-3760,
    -6199,
    3968), (7360,
    -3200, 1975)), 1, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0241 : BasePool := (.node gPool6p60_pool60Part0239
    gPool6p60_pool60Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0242 : BasePool := (.node gPool6p60_pool60Part0238
    gPool6p60_pool60Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0243 : BasePool := (.leaf ⟨((505, -2876, 7732), (1340,
    -7615,
    -2920), (8140, 1432, 1)), 1, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0244 : BasePool := (.leaf ⟨((-2975, -7268, -2576),
    (-2300,
    -1799, 7732),
    (-7360, 3500, -1375)), 1, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0245 : BasePool := (.node gPool6p60_pool60Part0243
    gPool6p60_pool60Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0246 : BasePool := (.leaf ⟨((4705, 6268, -2624), (5660,
    -1849,
    5732), (3760, -5060, -5345)), 1, 6, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0247 : BasePool := (.leaf ⟨((6265, -3500, -4100), (-340,
    6017,
    -5656), (5380, 4456, 4417)), 1, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0248 : BasePool := (.node gPool6p60_pool60Part0246
    gPool6p60_pool60Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0249 : BasePool := (.node gPool6p60_pool60Part0245
    gPool6p60_pool60Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0250 : BasePool := (.node gPool6p60_pool60Part0242
    gPool6p60_pool60Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0251 : BasePool := (.node gPool6p60_pool60Part0235
    gPool6p60_pool60Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0252 : BasePool := (.node gPool6p60_pool60Part0220
    gPool6p60_pool60Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0253 : BasePool := (.node gPool6p60_pool60Part0189
    gPool6p60_pool60Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0254 : BasePool := (.node gPool6p60_pool60Part0126
    gPool6p60_pool60Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0255 : BasePool := (.leaf ⟨((-185, -6476, -5132), (8140,
    -1025, 1000), (-1420, -5032, 6401)), 1, 6, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0256 : BasePool := (.leaf ⟨((-1735, 8060, -580), (7900,
    1567, -1856), (-1700, -944, -8033)), 1, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0257 : BasePool := (.node gPool6p60_pool60Part0255
    gPool6p60_pool60Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0258 : BasePool := (.leaf ⟨((505, 7732, -2876), (8140, 1,
    1432), (1340, -2920, -7615)), 1, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0259 : BasePool := (.leaf ⟨((3071, -7672, -140), (-6440,
    -2495, -4540), (4172, 1796, -6905)), 2, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0260 : BasePool := (.node gPool6p60_pool60Part0258
    gPool6p60_pool60Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0261 : BasePool := (.node gPool6p60_pool60Part0257
    gPool6p60_pool60Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0262 : BasePool := (.leaf ⟨((5407, 2176, -5860), (-6224,
    2593, -4780), (580, 7540, 3335)), 2, 1, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0263 : BasePool := (.leaf ⟨((1033, 1144, 8120), (56,
    8183,
    -1160), (-8200, 200, 1015)), 2, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0264 : BasePool := (.node gPool6p60_pool60Part0262
    gPool6p60_pool60Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0265 : BasePool := (.leaf ⟨((-6217, -256, 5440), (256,
    8233,
    680), (-5440, 680, -6185)), 2, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0266 : BasePool := (.leaf ⟨((-1663, 440, -8084), (-7400,
    3265, 1700), (3284, 7580, -263)), 2, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0267 : BasePool := (.node gPool6p60_pool60Part0265
    gPool6p60_pool60Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0268 : BasePool := (.node gPool6p60_pool60Part0264
    gPool6p60_pool60Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0269 : BasePool := (.node gPool6p60_pool60Part0261
    gPool6p60_pool60Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0270 : BasePool := (.leaf ⟨((2887, 6580, -4084), (-5260,
    4865, 4120), (5684, 1160, 5887)), 2, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0271 : BasePool := (.leaf ⟨((-641, 8200, 812), (-5912,
    -1025, 5684), (5740, -140, 5945)), 2, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0272 : BasePool := (.node gPool6p60_pool60Part0270
    gPool6p60_pool60Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0273 : BasePool := (.leaf ⟨((-4735, 6740, -680), (-916,
    185,
    8212), (6712, 4780, 641)), 2, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0274 : BasePool := (.leaf ⟨((377, -580, 8236), (3140,
    -7615,
    -680), (7636, 3160, -127)), 2, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0275 : BasePool := (.node gPool6p60_pool60Part0273
    gPool6p60_pool60Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0276 : BasePool := (.node gPool6p60_pool60Part0272
    gPool6p60_pool60Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0277 : BasePool := (.leaf ⟨((-7969, 20, -2192), (-692,
    -7865, 2444), (-2080, 2540, 7585)), 2, 2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0278 : BasePool := (.leaf ⟨((-1975, 1856, -7808), (7360,
    3625, -1000), (3200, -7192, -2519)), 2, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0279 : BasePool := (.node gPool6p60_pool60Part0277
    gPool6p60_pool60Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0280 : BasePool := (.leaf ⟨((6535, -4820, -1540), (3020,
    1697, 7504), (-4060, -6496, 3103)), 2, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0281 : BasePool := (.leaf ⟨((-4735, -5800, -3500), (4760,
    -5887, 3316), (-4820, -116, 6713)), 2, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0282 : BasePool := (.node gPool6p60_pool60Part0280
    gPool6p60_pool60Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0283 : BasePool := (.node gPool6p60_pool60Part0279
    gPool6p60_pool60Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0284 : BasePool := (.node gPool6p60_pool60Part0276
    gPool6p60_pool60Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0285 : BasePool := (.node gPool6p60_pool60Part0269
    gPool6p60_pool60Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0286 : BasePool := (.leaf ⟨((1345, 5704, 5828), (-1240,
    -5695, 5860), (8060, -1828, -71)),
    2, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0287 : BasePool := (.leaf ⟨((-2335, -3328, -7196), (7280,
    -3871, -572), (-3140, -6500, 4025)), 2, 6,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0288 : BasePool := (.node gPool6p60_pool60Part0286
    gPool6p60_pool60Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0289 : BasePool := (.leaf ⟨((3625, -1856, -7192), (7360,
    1975, 3200), (1000, -7808, 2519)), 2, 6,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0290 : BasePool := (.leaf ⟨((4865, -5992, 2956), (4120,
    5569, 4508), (-5260, -1180, 6265)), 2, 6, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0291 : BasePool := (.node gPool6p60_pool60Part0289
    gPool6p60_pool60Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0292 : BasePool := (.node gPool6p60_pool60Part0288
    gPool6p60_pool60Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0293 : BasePool := (.leaf ⟨((-2815, -3020, 7160), (7732,
    -1849, 2260), (776, 7468, 3455)), 3,
    1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0294 : BasePool := (.leaf ⟨((1663, 8084, -440), (-3284,
    263,
    -7580), (-7400, 1700, 3265)), 3, 1, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0295 : BasePool := (.node gPool6p60_pool60Part0293
    gPool6p60_pool60Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0296 : BasePool := (.leaf ⟨((-2887, 4084, -6580), (-5684,
    -5887, -1160), (-5260, 4120, 4865)), 3, 1,
    7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0297 : BasePool := (.leaf ⟨((-4735, -680, 6740), (6712,
    641,
    4780), (-916, 8212, 185)), 3, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0298 : BasePool := (.node gPool6p60_pool60Part0296
    gPool6p60_pool60Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0299 : BasePool := (.node gPool6p60_pool60Part0295
    gPool6p60_pool60Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0300 : BasePool := (.node gPool6p60_pool60Part0292
    gPool6p60_pool60Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0301 : BasePool := (.leaf ⟨((-5279, 6128, -1700), (-5120,
    -2785, 5860), (3772, 4796, 5575)),
    3, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0302 : BasePool := (.leaf ⟨((377, 8236, -580), (-7636,
    127,
    -3160), (-3140, 680, 7615)), 3, 1, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0303 : BasePool := (.node gPool6p60_pool60Part0301
    gPool6p60_pool60Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0304 : BasePool := (.leaf ⟨((3071, -140, -7672), (-4172,
    6905, -1796), (6440, 4540, 2495)), 3, 2, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0305 : BasePool := (.leaf ⟨((5407, -5860, 2176), (-580,
    -3335, -7540), (6224, 4780, -2593)), 3, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0306 : BasePool := (.node gPool6p60_pool60Part0304
    gPool6p60_pool60Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0307 : BasePool := (.node gPool6p60_pool60Part0303
    gPool6p60_pool60Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0308 : BasePool := (.leaf ⟨((1033, 8120, 1144), (8200,
    -1015, -200), (-56, 1160, -8183)), 3, 2, 2,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0309 : BasePool := (.leaf ⟨((6569, 280, -5008), (2408,
    -7415, 2744), (-4400, -3640, -5975)), 3, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0310 : BasePool := (.node gPool6p60_pool60Part0308
    gPool6p60_pool60Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0311 : BasePool := (.leaf ⟨((-4255, 5440, -4540), (-7024,
    -3935, 1868), (-932, 4820, 6649)), 3, 2, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0312 : BasePool := (.leaf ⟨((4897, 1460, 6496), (6380,
    -3335, -4060), (1904, 7420, -3103)), 3, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0313 : BasePool := (.node gPool6p60_pool60Part0311
    gPool6p60_pool60Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0314 : BasePool := (.node gPool6p60_pool60Part0310
    gPool6p60_pool60Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0315 : BasePool := (.node gPool6p60_pool60Part0307
    gPool6p60_pool60Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0316 : BasePool := (.node gPool6p60_pool60Part0300
    gPool6p60_pool60Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0317 : BasePool := (.node gPool6p60_pool60Part0285
    gPool6p60_pool60Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0318 : BasePool := (.leaf ⟨((-6217, 5440, -256), (5440,
    6185, -680), (-256,
    -680, -8233)), 3, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0319 : BasePool := (.leaf ⟨((-1975, -7808, 1856), (3200,
    -2519, -7192), (7360,
    -1000, 3625)), 3, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0320 : BasePool := (.node gPool6p60_pool60Part0318
    gPool6p60_pool60Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0321 : BasePool := (.leaf ⟨((6535, -1540, -4820), (-4060,
    3103, -6496),
    (3020, 7504, 1697)), 3, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0322 : BasePool := (.leaf ⟨((-2345, -5632, -5576),
    (-7040,
    4151, -1232),
    (3640, 4400, -5975)), 3, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0323 : BasePool := (.node gPool6p60_pool60Part0321
    gPool6p60_pool60Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0324 : BasePool := (.node gPool6p60_pool60Part0320
    gPool6p60_pool60Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0325 : BasePool := (.leaf ⟨((-1415, -4708, -6644), (-220,
    -6719, 4808), (-8140, 1000, 1025)), 3, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0326 : BasePool := (.leaf ⟨((-3265, 4900, -5800), (-4900,
    3463,
    5684), (5800, 5684, 1537)), 3, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0327 : BasePool := (.node gPool6p60_pool60Part0325
    gPool6p60_pool60Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0328 : BasePool := (.leaf ⟨((-1015, -1160, 8120), (200,
    -8183,
    -1144), (8200, 56, 1033)), 3, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0329 : BasePool := (.leaf ⟨((3625, -7192, -1856), (-1000,
    -2519, 7808),
    (-7360, -3200, -1975)), 3, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0330 : BasePool := (.node gPool6p60_pool60Part0328
    gPool6p60_pool60Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0331 : BasePool := (.node gPool6p60_pool60Part0327
    gPool6p60_pool60Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0332 : BasePool := (.node gPool6p60_pool60Part0324
    gPool6p60_pool60Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0333 : BasePool := (.leaf ⟨((-545, 7340, -3760),
    (-6388, -2759, -4460), (-5216, 2612, 5855)), 4, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0334 : BasePool := (.leaf ⟨((4639, -6748, -1120),
    (6020, 3385, 4540), (-3248, -3364, 6815)), 4, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0335 : BasePool := (.node gPool6p60_pool60Part0333
    gPool6p60_pool60Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0336 : BasePool := (.leaf ⟨((-4985, -4780,
    -4540), (692, 5281, -6320), (6556, -4192, -2785)), 4, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0337 : BasePool := (.leaf ⟨((5545, -4840,
    -3760), (-2792, 2519, -7360), (5456, 6208, 55)), 4, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0338 : BasePool := (.node gPool6p60_pool60Part0336
    gPool6p60_pool60Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0339 : BasePool := (.node gPool6p60_pool60Part0335
    gPool6p60_pool60Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0340 : BasePool := (.leaf ⟨((4639,
    -1120, -6748), (-3248, 6815, -3364), (6020, 4540, 3385)), 4, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0341 : BasePool := (.leaf ⟨((-3265,
    -3704, 6628), (440, -7295, -3860), (7580, -1172, 3079)), 4, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0342 : BasePool := (.node gPool6p60_pool60Part0340
    gPool6p60_pool60Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0343 : BasePool := (.leaf ⟨((3455,
    -7316, -1688), (-4460, -505, -6940), (6040, 3812, -4159)), 4, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0344 : BasePool := (.leaf ⟨((-7735,
    -1760, 2320), (-800, -5047, -6496), (2800, -6304, 4553)), 4, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0345 : BasePool := (.node gPool6p60_pool60Part0343
    gPool6p60_pool60Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0346 : BasePool := (.node gPool6p60_pool60Part0342
    gPool6p60_pool60Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0347 : BasePool := (.node gPool6p60_pool60Part0339
    gPool6p60_pool60Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0348 : BasePool := (.node gPool6p60_pool60Part0332
    gPool6p60_pool60Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0349 : BasePool := (.leaf ⟨((-4985, -4108, 5156), (3020,
    -7169, -2792), (5860, 200, 5825)), 4, 5,
    6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0350 : BasePool := (.leaf ⟨((-3415, 6520, 3760), (7160,
    4087, -584), (-2320, 3016, -7337)), 4, 5, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0351 : BasePool := (.node gPool6p60_pool60Part0349
    gPool6p60_pool60Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0352 : BasePool := (.leaf ⟨((-385, -8216, -812), (5240,
    385,
    -6380), (6380, -812, 5191)), 4, 6, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0353 : BasePool := (.leaf ⟨((-3455, 1688, 7316), (6040,
    -4159, 3812), (4460, 6940, 505)), 4, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0354 : BasePool := (.node gPool6p60_pool60Part0352
    gPool6p60_pool60Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0355 : BasePool := (.node gPool6p60_pool60Part0351
    gPool6p60_pool60Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0356 : BasePool := (.leaf ⟨((4985, -5156, 4108), (5860,
    5825, 200), (-3020, 2792, 7169)), 4, 6, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0357 : BasePool := (.leaf ⟨((3415, -3760, -6520), (2320,
    7337, -3016), (7160, -584, 4087)), 4, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0358 : BasePool := (.node gPool6p60_pool60Part0356
    gPool6p60_pool60Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0359 : BasePool := (.leaf ⟨((-6815, 2320, -4060), (-4640,
    -2465, 6380), (580, 7540, 3335)), 2, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0360 : BasePool := (.leaf ⟨((3325, 266, 7562), (3610,
    -7315,
    -1330), (6650, 3838, -3059)), 4, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0361 : BasePool := (.node gPool6p60_pool60Part0359
    gPool6p60_pool60Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0362 : BasePool := (.node gPool6p60_pool60Part0358
    gPool6p60_pool60Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0363 : BasePool := (.node gPool6p60_pool60Part0355
    gPool6p60_pool60Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0364 : BasePool := (.leaf ⟨((6045, 3510, -4410), (5310,
    -5715, 2730), (-1890, -4830,
    -6435)), 0, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0365 : BasePool := (.leaf ⟨((-435, -7830, 2610), (3510,
    -2541, -7038), (7470, 738,
    3459)), 0, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0366 : BasePool := (.node gPool6p60_pool60Part0364
    gPool6p60_pool60Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0367 : BasePool := (.leaf ⟨((-435, 2610, -7830), (7470,
    3459, 738), (3510, -7038,
    -2541)), 0, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0368 : BasePool := (.leaf ⟨((6985, 3760, 2320), (2320,
    -6815, 4060), (3760, -2780,
    -6815)), 1, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0369 : BasePool := (.node gPool6p60_pool60Part0367
    gPool6p60_pool60Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0370 : BasePool := (.node gPool6p60_pool60Part0366
    gPool6p60_pool60Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0371 : BasePool := (.leaf ⟨((2785, 4540, 6320), (-580,
    6815,
    -4640),
    (-7760, 1120, 2615)), 2, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0372 : BasePool := (.leaf ⟨((-3885, 270, -7290), (-270,
    -8259, -162),
    (-7290, 162, 3891)), 0, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0373 : BasePool := (.node gPool6p60_pool60Part0371
    gPool6p60_pool60Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0374 : BasePool := (.leaf ⟨((-2115, -6990, 3870), (5310,
    -4221,
    -4722), (5970, 1278, 5571)), 0, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0375 : BasePool := (.leaf ⟨((1535, 140, 8120), (-140,
    8263,
    -116),
    (-8120, -116, 1537)), 1, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0376 : BasePool := (.node gPool6p60_pool60Part0374
    gPool6p60_pool60Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0377 : BasePool := (.node gPool6p60_pool60Part0373
    gPool6p60_pool60Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0378 : BasePool := (.node gPool6p60_pool60Part0370
    gPool6p60_pool60Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0379 : BasePool := (.node gPool6p60_pool60Part0363
    gPool6p60_pool60Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0380 : BasePool := (.node gPool6p60_pool60Part0348
    gPool6p60_pool60Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0381 : BasePool := (.node gPool6p60_pool60Part0317
    gPool6p60_pool60Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0382 : BasePool := (.leaf ⟨((-1535, -8120, -140), (8120,
    -1537, 116), (-140, -116, 8263)), 1, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0383 : BasePool := (.leaf ⟨((65,
    -6440, 5180), (-3640, -4673, -5764), (7420, -2236, -2873)), 3, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0384 : BasePool := (.node gPool6p60_pool60Part0382
    gPool6p60_pool60Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0385 : BasePool := (.leaf ⟨((7225, -3196, -2428), (-3140,
    -7615, 680), (-2500, 328, -7871)), 4, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0386 : BasePool := (.leaf ⟨((7225, -2428, -3196), (-2500,
    -7871, 328), (-3140, 680, -7615)), 4, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0387 : BasePool := (.node gPool6p60_pool60Part0385
    gPool6p60_pool60Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0388 : BasePool := (.node gPool6p60_pool60Part0384
    gPool6p60_pool60Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0389 : BasePool := (.leaf ⟨((6045, -1890, -5310), (4410,
    6435, 2730), (3510, -4830, 5715)), 0, 0, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0390 : BasePool := (.leaf ⟨((7587, -3270, -234), (-666,
    -2115, 7962), (-3210, -7290, -2205)), 0, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0391 : BasePool := (.node gPool6p60_pool60Part0389
    gPool6p60_pool60Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0392 : BasePool := (.leaf ⟨((4865, 1160, 6580), (-6680,
    1015, 4760), (-140, -8120, 1535)), 2, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0393 : BasePool := (.leaf ⟨((333, -5706, 5970), (-2730,
    -5715, -5310), (7794, -1758, -2115)), 0, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0394 : BasePool := (.node gPool6p60_pool60Part0392
    gPool6p60_pool60Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0395 : BasePool := (.node gPool6p60_pool60Part0391
    gPool6p60_pool60Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0396 : BasePool := (.node gPool6p60_pool60Part0388
    gPool6p60_pool60Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0397 : BasePool := (.leaf ⟨((5517, -5370, 3006), (1494,
    5085, 6342), (-5970, -3690, 4365)),
    0, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0398 : BasePool := (.leaf ⟨((6867, -3210, -3294), (-1494,
    -7155, 3858), (-4350, -2610, -6525)), 0,
    2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0399 : BasePool := (.node gPool6p60_pool60Part0397
    gPool6p60_pool60Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0400 : BasePool := (.leaf ⟨((263, 1540, -8116), (-8260,
    -65,
    -280), (-116, 8120, 1537)), 3,
    2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0401 : BasePool := (.leaf ⟨((199, -2668, 7820), (-7820,
    2465, 1040), (-2668, -7424, -2465)), 4, 1, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0402 : BasePool := (.node gPool6p60_pool60Part0400
    gPool6p60_pool60Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0403 : BasePool := (.node gPool6p60_pool60Part0399
    gPool6p60_pool60Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0404 : BasePool := (.leaf ⟨((97, 6500, -5104), (1660,
    4985,
    6380), (8096, -1100, -1247)), 4,
    2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0405 : BasePool := (.leaf ⟨((7937, 1420, 1816), (-1460,
    8135, 20), (-1784, -340, 8063)), 4, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0406 : BasePool := (.node gPool6p60_pool60Part0404
    gPool6p60_pool60Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0407 : BasePool := (.leaf ⟨((4537, 3620, -5884), (-580,
    -6815, -4640), (-6884, 2960, -3487)), 4, 2, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0408 : BasePool := (.leaf ⟨((-1375, 6700, 4640), (-3500,
    -4735, 5800), (7360, -1000, 3625)), 3, 0, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0409 : BasePool := (.node gPool6p60_pool60Part0407
    gPool6p60_pool60Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0410 : BasePool := (.node gPool6p60_pool60Part0406
    gPool6p60_pool60Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0411 : BasePool := (.node gPool6p60_pool60Part0403
    gPool6p60_pool60Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0412 : BasePool := (.node gPool6p60_pool60Part0396
    gPool6p60_pool60Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0413 : BasePool := (.leaf ⟨((-4735, -5960, -3220), (6280,
    -5335, 640),
    (-2540, -2080, 7585)), 3, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0414 : BasePool := (.leaf ⟨((-5825, 860, 5800), (3676,
    6905,
    2668), (-4568,
    4460, -5249)), 3, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0415 : BasePool := (.node gPool6p60_pool60Part0413
    gPool6p60_pool60Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0416 : BasePool := (.leaf ⟨((-6045, -5454, -1422), (1890,
    3,
    -8046), (5310,
    -6210, 1245)), 0, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0417 : BasePool := (.leaf ⟨((-5085, -6174, -2082),
    (-5970,
    3357, 4626), (-2610,
    4350, -6525)), 0, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0418 : BasePool := (.node gPool6p60_pool60Part0416
    gPool6p60_pool60Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0419 : BasePool := (.node gPool6p60_pool60Part0415
    gPool6p60_pool60Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0420 : BasePool := (.leaf ⟨((6985, 4400, 400), (3280,
    -4663,
    -5984), (-2960, 5216, -5687)), 3, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0421 : BasePool := (.leaf ⟨((-6003, -4350, -3654), (5046,
    -6525,
    -522), (-2610, -2610, 7395)), 0, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0422 : BasePool := (.node gPool6p60_pool60Part0420
    gPool6p60_pool60Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0423 : BasePool := (.leaf ⟨((-7395, 2610, 2610), (-3654,
    -6003, -4350), (522, -5046, 6525)), 0, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0424 : BasePool := (.leaf ⟨((6061, -5510, -1102), (3002,
    1805,
    7486), (-4750, -5890, 3325)), 2, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0425 : BasePool := (.node gPool6p60_pool60Part0423
    gPool6p60_pool60Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0426 : BasePool := (.node gPool6p60_pool60Part0422
    gPool6p60_pool60Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0427 : BasePool := (.node gPool6p60_pool60Part0419
    gPool6p60_pool60Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0428 : BasePool := (.leaf ⟨((-7155, -3510,
    -2190), (-2610, 435, 7830), (-3210, 7470, -1485)), 0, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0429 : BasePool := (.leaf ⟨((3885, 4590, 5670),
    (7290, -2205, -3210), (-270, 6510, -5085)), 0, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0430 : BasePool := (.node gPool6p60_pool60Part0428
    gPool6p60_pool60Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0431 : BasePool := (.leaf ⟨((-5149, -3382,
    -5510), (-2090, -5795, 5510), (-6118, 4826, 2755)), 2, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0432 : BasePool := (.leaf ⟨((-5491, -1862,
    -5890), (-2470, 7885, -190), (5662, 1634, -5795)), 3, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0433 : BasePool := (.node gPool6p60_pool60Part0431
    gPool6p60_pool60Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0434 : BasePool := (.node gPool6p60_pool60Part0430
    gPool6p60_pool60Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0435 : BasePool := (.leaf ⟨((-55, -7360, -3760), (-640,
    -3745, 7340), (-8240, 340, -545)), 1, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0436 : BasePool := (.leaf ⟨((-6531, -5058, -270), (3042,
    -4269, 6390), (-4050, 4950, 5235)), 0, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0437 : BasePool := (.node gPool6p60_pool60Part0435
    gPool6p60_pool60Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0438 : BasePool := (.leaf ⟨((-6045, -1890, 5310), (-5454,
    -3, -6210), (1422, -8046, -1245)), 0, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0439 : BasePool := (.leaf ⟨((2695, 6860, -3740), (1540,
    -4345, -6860), (-7660, 1540, -2695)), 3, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0440 : BasePool := (.node gPool6p60_pool60Part0438
    gPool6p60_pool60Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0441 : BasePool := (.node gPool6p60_pool60Part0437
    gPool6p60_pool60Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0442 : BasePool := (.node gPool6p60_pool60Part0434
    gPool6p60_pool60Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0443 : BasePool := (.node gPool6p60_pool60Part0427
    gPool6p60_pool60Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0444 : BasePool := (.node gPool6p60_pool60Part0412
    gPool6p60_pool60Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0445 : BasePool := (.leaf ⟨((3357, -4350, 6174), (4626,
    6525, 2082), (-5970,
    2610, 5085)), 0, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0446 : BasePool := (.leaf ⟨((-4221, -5310, -4722), (6990,
    -2115, -3870), (1278,
    -5970, 5571)), 0, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0447 : BasePool := (.node gPool6p60_pool60Part0445
    gPool6p60_pool60Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0448 : BasePool := (.leaf ⟨((4077, 1914, -6930), (4950,
    -6525, 1110),
    (-5214, -4698, -4365)), 0, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0449 : BasePool := (.leaf ⟨((2835, -6030, 4890), (-7746,
    -2547, 1350),
    (522, -5046, -6525)), 0, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0450 : BasePool := (.node gPool6p60_pool60Part0448
    gPool6p60_pool60Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0451 : BasePool := (.node gPool6p60_pool60Part0447
    gPool6p60_pool60Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0452 : BasePool := (.leaf ⟨((3357, 6174, -4350), (-5970,
    5085, 2610), (4626, 2082, 6525)), 0, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0453 : BasePool := (.leaf ⟨((-5085, -5670, 3210), (-5046,
    6003,
    2610), (-4122, -354, -7155)), 0, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0454 : BasePool := (.node gPool6p60_pool60Part0452
    gPool6p60_pool60Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0455 : BasePool := (.leaf ⟨((-7585, -1420, -2960), (-140,
    7585, -3280), (3280, -2960, -6985)), 2, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0456 : BasePool := (.leaf ⟨((7585, 2080, 2540), (-640,
    -5335,
    6280), (3220, -5960, -4735)), 2, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0457 : BasePool := (.node gPool6p60_pool60Part0455
    gPool6p60_pool60Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0458 : BasePool := (.node gPool6p60_pool60Part0454
    gPool6p60_pool60Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0459 : BasePool := (.node gPool6p60_pool60Part0451
    gPool6p60_pool60Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0460 : BasePool := (.leaf ⟨((-8253, 270,
    354), (-354, -7965, -2178), (270, -2190, 7965)), 0, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0461 : BasePool := (.leaf ⟨((-5715, -90, 5970),
    (-5862, -1485, -5634), (1134, -8130, 963)), 0, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0462 : BasePool := (.node gPool6p60_pool60Part0460
    gPool6p60_pool60Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0463 : BasePool := (.leaf ⟨((6525, 2610, 4350),
    (-3858, 7155, 1494), (-3294, -3210, 6867)), 0, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0464 : BasePool := (.leaf ⟨((3415, 7120, 2440), (-7472,
    3529, 160), (-904, -2272, 7895)), 1, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0465 : BasePool := (.node gPool6p60_pool60Part0463
    gPool6p60_pool60Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0466 : BasePool := (.node gPool6p60_pool60Part0462
    gPool6p60_pool60Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0467 : BasePool := (.leaf ⟨((-3385, 6020, -4540),
    (-6748, -4639, -1120), (-3364, 3248, 6815)), 1, 1, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0468 : BasePool := (.leaf ⟨((4343, -3976, -5800),
    (5176, -2807, 5800), (-4760, -6680, 1015)), 1, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0469 : BasePool := (.node gPool6p60_pool60Part0467
    gPool6p60_pool60Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0470 : BasePool := (.leaf ⟨((5569, -4508, 4120),
    (-1180, -6265, -5260), (5992, 2956, -4865)), 1, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0471 : BasePool := (.leaf ⟨((5503, -3896, 4780),
    (-904, -6847, -4540), (6100, 2500, -4985)), 1, 1, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0472 : BasePool := (.node gPool6p60_pool60Part0470
    gPool6p60_pool60Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0473 : BasePool := (.node gPool6p60_pool60Part0469
    gPool6p60_pool60Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0474 : BasePool := (.node gPool6p60_pool60Part0466
    gPool6p60_pool60Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0475 : BasePool := (.node gPool6p60_pool60Part0459
    gPool6p60_pool60Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0476 : BasePool := (.leaf ⟨((3415, 2440, 7120), (904,
    -7895,
    2272), (7472, -160, -3529)), 1, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0477 : BasePool := (.leaf ⟨((-3385, -4540, 6020), (3364,
    -6815, -3248), (6748, 1120, 4639)), 1, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0478 : BasePool := (.node gPool6p60_pool60Part0476
    gPool6p60_pool60Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0479 : BasePool := (.leaf ⟨((5335, -4640, -4280), (6304,
    3625, 3928), (-328, -5800, 5879)), 1, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0480 : BasePool := (.leaf ⟨((-4537, -6700, -1684), (6740,
    -4735, 680), (-1516, -1000, 8063)), 1, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0481 : BasePool := (.node gPool6p60_pool60Part0479
    gPool6p60_pool60Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0482 : BasePool := (.node gPool6p60_pool60Part0478
    gPool6p60_pool60Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0483 : BasePool := (.leaf ⟨((-5335, 4280, 4640), (-328,
    5879, -5800), (-6304, -3928, -3625)), 1, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0484 : BasePool := (.leaf ⟨((7777, -2336, 1540), (1936,
    7777, 2020), (-2020, -1540, 7865)), 1, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0485 : BasePool := (.node gPool6p60_pool60Part0483
    gPool6p60_pool60Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0486 : BasePool := (.leaf ⟨((4537, 1684, 6700), (-1516,
    8063, -1000), (-6740, -680, 4735)), 1, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0487 : BasePool := (.leaf ⟨((-5575, -6100, 140), (3668,
    -3199, 6680), (-4876, 4568, 4865)), 1, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0488 : BasePool := (.node gPool6p60_pool60Part0486
    gPool6p60_pool60Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0489 : BasePool := (.node gPool6p60_pool60Part0485
    gPool6p60_pool60Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0490 : BasePool := (.node gPool6p60_pool60Part0482
    gPool6p60_pool60Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0491 : BasePool := (.leaf ⟨((4183, -344, 7120), (6056,
    -4183, -3760), (3760, 7120, -1865)),
    1, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0492 : BasePool := (.leaf ⟨((-7807, 2324, -1400), (1876,
    1543, -7900), (-1960, -7780, -1985)), 2,
    1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0493 : BasePool := (.node gPool6p60_pool60Part0491
    gPool6p60_pool60Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0494 : BasePool := (.leaf ⟨((-3199, 3668, -6680), (-6100,
    -5575, -140), (-4568, 4876, 4865)),
    2, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0495 : BasePool := (.leaf ⟨((-4225, 2360, 6700), (7064,
    575,
    4252), (748, 7900, -2311)), 2, 2, 3,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0496 : BasePool := (.node gPool6p60_pool60Part0494
    gPool6p60_pool60Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0497 : BasePool := (.node gPool6p60_pool60Part0493
    gPool6p60_pool60Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0498 : BasePool := (.leaf ⟨((7175, -2140, -3500), (-3364,
    -7105, -2552), (-2348, 3640,
    -7039)), 2, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0499 : BasePool := (.leaf ⟨((-2209, 1100, 7888), (4012,
    7225, 116), (-6880, 3860, -2465)),
    2, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0500 : BasePool := (.node gPool6p60_pool60Part0498
    gPool6p60_pool60Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0501 : BasePool := (.leaf ⟨((-7073, 3760, 2036), (-3200,
    -7265, 2300), (2836, 1180, 7673)),
    2, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0502 : BasePool := (.leaf ⟨((5407, 580, 6224), (5860,
    -3335,
    -4780), (2176, 7540, -2593)), 2, 3,
    3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0503 : BasePool := (.node gPool6p60_pool60Part0501
    gPool6p60_pool60Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0504 : BasePool := (.node gPool6p60_pool60Part0500
    gPool6p60_pool60Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0505 : BasePool := (.node gPool6p60_pool60Part0497
    gPool6p60_pool60Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0506 : BasePool := (.node gPool6p60_pool60Part0490
    gPool6p60_pool60Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0507 : BasePool := (.node gPool6p60_pool60Part0475
    gPool6p60_pool60Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0508 : BasePool := (.node gPool6p60_pool60Part0444
    gPool6p60_pool60Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0509 : BasePool := (.node gPool6p60_pool60Part0381
    gPool6p60_pool60Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p60_pool60Part0510 : BasePool := (.node gPool6p60_pool60Part0254
    gPool6p60_pool60Part0509)

/-- Generated certificate root. -/
noncomputable def pool60 : BasePool := gPool6p60_pool60Part0510

theorem pool60_ok : poolValid 19 29 dirs19 dirs29 pool60 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
