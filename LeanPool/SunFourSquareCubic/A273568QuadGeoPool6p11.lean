/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p11 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool11` for the quad geo pool6p11 case. -/
noncomputable abbrev gPool6p11_pool11Part0000 : BasePool := (.leaf ⟨((-5855, -1040, -5740),
    (-5824,
    1505, 5668), (332, 8060, -1799)), 2, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0001 : BasePool := (.leaf ⟨((4535, 4640, -5120), (3616,
    3625,
    6488), (5888, -5800, -41)), 2, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0002 : BasePool := (.node gPool6p11_pool11Part0000
    gPool6p11_pool11Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0003 : BasePool := (.leaf ⟨((6913, -3380, -3016), (3380,
    185,
    7540), (-3016, -7540, 1537)), 2, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0004 : BasePool := (.leaf ⟨((-7841, -80, 2612), (-1312,
    7265, -3716),
    (-2260, -3940, -6905)), 2, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0005 : BasePool := (.node gPool6p11_pool11Part0003
    gPool6p11_pool11Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0006 : BasePool := (.node gPool6p11_pool11Part0002
    gPool6p11_pool11Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0007 : BasePool := (.leaf ⟨((-2047, -7540, -2696), (5620,
    -3335, 5060), (-5704, -580, 5953)), 2, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0008 : BasePool := (.leaf ⟨((4343, 6440, 2824), (-1880,
    -2135,
    7760), (6776, -4720, 343)), 2, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0009 : BasePool := (.node gPool6p11_pool11Part0007
    gPool6p11_pool11Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0010 : BasePool := (.leaf ⟨((3335, 7340, -1820), (-5684,
    3745,
    4688), (4988, -640, 6559)), 2, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0011 : BasePool := (.leaf ⟨((647, 4340, -7004), (6220,
    -4865, -2440),
    (-5404, -5080, -3647)), 2, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0012 : BasePool := (.node gPool6p11_pool11Part0010
    gPool6p11_pool11Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0013 : BasePool := (.node gPool6p11_pool11Part0009
    gPool6p11_pool11Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0014 : BasePool := (.node gPool6p11_pool11Part0006
    gPool6p11_pool11Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0015 : BasePool := (.leaf ⟨((-5887, -5800, -116),
    (4760, -4735, -4820), (3316, -3500, 6713)), 2, 2, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0016 : BasePool := (.leaf ⟨((7199, -2320, -3332), (32,
    6815, -4676), (4060, 4060, 5945)), 2, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0017 : BasePool := (.node gPool6p11_pool11Part0015
    gPool6p11_pool11Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0018 : BasePool := (.leaf ⟨((5641, 6040, -88), (5912,
    -5545, -1616), (-1240, 1040, -8105)), 2, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0019 : BasePool := (.leaf ⟨((-5249, 4780, 4232), (2668,
    -3335, 7076), (5800, 5860, 575)), 2, 3, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0020 : BasePool := (.node gPool6p11_pool11Part0018
    gPool6p11_pool11Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0021 : BasePool := (.node gPool6p11_pool11Part0017
    gPool6p11_pool11Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0022 : BasePool := (.leaf ⟨((-3497, 2920, 6896),
    (5480, 6185, 160), (-5104, 4640, -4553)), 2, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0023 : BasePool := (.leaf ⟨((4729, -5180, -4372), (-5572,
    65, -6104), (3860, 6440, -3455)), 2, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0024 : BasePool := (.node gPool6p11_pool11Part0022
    gPool6p11_pool11Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0025 : BasePool := (.leaf ⟨((4553, -6160, -3104), (-2320,
    2135, -7640), (6496, 5080, -553)), 2, 3, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0026 : BasePool := (.leaf ⟨((7105, 4060, 1160), (-676,
    3335,
    -7532), (-4168, 6380, 3199)), 2, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0027 : BasePool := (.node gPool6p11_pool11Part0025
    gPool6p11_pool11Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0028 : BasePool := (.node gPool6p11_pool11Part0024
    gPool6p11_pool11Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0029 : BasePool := (.node gPool6p11_pool11Part0021
    gPool6p11_pool11Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0030 : BasePool := (.node gPool6p11_pool11Part0014
    gPool6p11_pool11Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0031 : BasePool := (.leaf ⟨((641,
    -4780, 6712), (8212, -185, -916), (680, 6740, 4735)), 2, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0032 : BasePool := (.leaf ⟨((599, 7400,
    -3632), (232, 3625, 7424), (8240, -640, 55)), 2, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0033 : BasePool := (.node gPool6p11_pool11Part0031
    gPool6p11_pool11Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0034 : BasePool := (.leaf ⟨((7225, -3140,
    -2500), (3196, 7615, -328), (2428, -680, 7871)), 2, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0035 : BasePool := (.leaf ⟨((7097, -580, -4196),
    (-2780, -6815, -3760), (-3196, 4640, -6047)), 2, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0036 : BasePool := (.node gPool6p11_pool11Part0034
    gPool6p11_pool11Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0037 : BasePool := (.node gPool6p11_pool11Part0033
    gPool6p11_pool11Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0038 : BasePool := (.leaf ⟨((6457,
    3100, 4124), (3620, 1985, -7160), (-3676, 7400, 193)), 2, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0039 : BasePool := (.leaf ⟨((-6535, -1540,
    -4820), (4036, -6335, -3448), (-3052, -5080, 5761)), 2, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0040 : BasePool := (.node gPool6p11_pool11Part0038
    gPool6p11_pool11Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0041 : BasePool := (.leaf ⟨((5447,
    -6100, -1196), (-500, -2015, 8000), (-6196, -5200, -1697)), 2, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0042 : BasePool := (.leaf ⟨((-5369,
    1540, 6092), (-892, 7745, -2744), (-6220, -2440, -4865)), 2, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0043 : BasePool := (.node gPool6p11_pool11Part0041
    gPool6p11_pool11Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0044 : BasePool := (.node gPool6p11_pool11Part0040
    gPool6p11_pool11Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0045 : BasePool := (.node gPool6p11_pool11Part0037
    gPool6p11_pool11Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0046 : BasePool := (.leaf ⟨((5921, 3440, -4628), (-2272,
    -4705, -6404), (-5300, 5860, -2425)), 2, 3, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0047 : BasePool := (.leaf ⟨((-2209, -6880, 4012), (7888,
    -2465, 116), (1100, 3860, 7225)), 2, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0048 : BasePool := (.node gPool6p11_pool11Part0046
    gPool6p11_pool11Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0049 : BasePool := (.leaf ⟨((-7519, 3380, 592), (2092,
    3385,
    7244), (2720, 6740, -3935)), 2, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0050 : BasePool := (.leaf ⟨((-7225, 3860, -1100), (-3884,
    -7295, -88), (-1012, 440, 8191)), 2, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0051 : BasePool := (.node gPool6p11_pool11Part0049
    gPool6p11_pool11Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0052 : BasePool := (.node gPool6p11_pool11Part0048
    gPool6p11_pool11Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0053 : BasePool := (.leaf ⟨((-7423, 2360, 2764), (-2920,
    -7615, -1340), (2164, -2180, 7673)), 2, 3,
    20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0054 : BasePool := (.leaf ⟨((-3455, -7160, -2260), (6952,
    -2111, -3940), (2836, -3548, 6905)), 2, 4, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0055 : BasePool := (.node gPool6p11_pool11Part0053
    gPool6p11_pool11Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0056 : BasePool := (.leaf ⟨((-6665, -4280, 2360), (-3448,
    1289, -7400), (3464, -6952, -2825)), 2, 4,
    3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0057 : BasePool := (.leaf ⟨((5249, 4568, -4460), (5800,
    -5825, 860), (-2668, -3676, -6905)), 2, 4, 3,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0058 : BasePool := (.node gPool6p11_pool11Part0056
    gPool6p11_pool11Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0059 : BasePool := (.node gPool6p11_pool11Part0055
    gPool6p11_pool11Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0060 : BasePool := (.node gPool6p11_pool11Part0052
    gPool6p11_pool11Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0061 : BasePool := (.node gPool6p11_pool11Part0045
    gPool6p11_pool11Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0062 : BasePool := (.node gPool6p11_pool11Part0030
    gPool6p11_pool11Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0063 : BasePool := (.leaf ⟨((2311, 4252, -6700), (-7900,
    575,
    -2360), (-748, 7064, 4225)), 2, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0064 : BasePool := (.leaf ⟨((6047, -3196, -4640), (4196,
    7097, 580),
    (3760, -2780, 6815)), 2, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0065 : BasePool := (.node gPool6p11_pool11Part0063
    gPool6p11_pool11Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0066 : BasePool := (.leaf ⟨((4927, 6364, 1880), (-3364,
    377,
    7540),
    (5720, -5260, 2815)), 2, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0067 : BasePool := (.leaf ⟨((2785, 3520, -6940), (5008,
    4831, 4460), (5956,
    -5708, -505)), 2, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0068 : BasePool := (.node gPool6p11_pool11Part0066
    gPool6p11_pool11Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0069 : BasePool := (.node gPool6p11_pool11Part0065
    gPool6p11_pool11Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0070 : BasePool := (.leaf ⟨((-5641, 1688, 5800), (2920,
    -6185,
    4640), (5288, 5216, 3625)), 2, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0071 : BasePool := (.leaf ⟨((-5545, -4840, 3760), (2792,
    2519, 7360),
    (-5456, 6208, -55)), 2, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0072 : BasePool := (.node gPool6p11_pool11Part0070
    gPool6p11_pool11Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0073 : BasePool := (.leaf ⟨((3193, 4876, -5860), (-6124,
    -2143,
    -5120), (-4540, 6320, 2785)), 2, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0074 : BasePool := (.leaf ⟨((7073, 2036, 3760), (2836,
    -7673,
    -1180), (3200, 2300, -7265)), 2, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0075 : BasePool := (.node gPool6p11_pool11Part0073
    gPool6p11_pool11Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0076 : BasePool := (.node gPool6p11_pool11Part0072
    gPool6p11_pool11Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0077 : BasePool := (.node gPool6p11_pool11Part0069
    gPool6p11_pool11Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0078 : BasePool := (.leaf ⟨((-5191, 4988,
    4060), (5180, 6335, -1160), (-3812, 1816, -7105)), 2, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0079 : BasePool := (.leaf ⟨((-6847, -904, 4540),
    (-3896, 5503, -4780), (-2500, -6100, -4985)), 2, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0080 : BasePool := (.node gPool6p11_pool11Part0078
    gPool6p11_pool11Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0081 : BasePool := (.leaf ⟨((8135, -1156,
    892), (1340, 3905, -7160), (580, 7192, 4031)), 2, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0082 : BasePool := (.leaf ⟨((-7735, -2800, -800),
    (1040, -4777, 6664), (-2720, 6136, 4823)), 2, 5, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0083 : BasePool := (.node gPool6p11_pool11Part0081
    gPool6p11_pool11Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0084 : BasePool := (.node gPool6p11_pool11Part0080
    gPool6p11_pool11Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0085 : BasePool := (.leaf ⟨((-5575,
    -3772, -4796), (1700, 5279, -6128), (5860, -5120, -2785)), 2, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0086 : BasePool := (.leaf ⟨((7175,
    -3196, 2572), (-2140, 1505, 7840), (-3500, -7472, 479)), 2, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0087 : BasePool := (.node gPool6p11_pool11Part0085
    gPool6p11_pool11Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0088 : BasePool := (.leaf ⟨((4255,
    7024, 932), (-5440, 3935, -4820), (-4540, 1868, 6649)), 2, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0089 : BasePool := (.leaf ⟨((6905, -2668,
    3676), (-4460, -5249, 4568), (860, -5800, -5825)), 2, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0090 : BasePool := (.node gPool6p11_pool11Part0088
    gPool6p11_pool11Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0091 : BasePool := (.node gPool6p11_pool11Part0087
    gPool6p11_pool11Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0092 : BasePool := (.node gPool6p11_pool11Part0084
    gPool6p11_pool11Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0093 : BasePool := (.node gPool6p11_pool11Part0077
    gPool6p11_pool11Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0094 : BasePool := (.leaf ⟨((1975, 6784, -4288), (-640,
    4535, 6880), (8000, -1312, 1609)), 2, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0095 : BasePool := (.leaf ⟨((-185, 1420, -8140), (-4780,
    6623, 1264), (6740, 4736, 673)), 2, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0096 : BasePool := (.node gPool6p11_pool11Part0094
    gPool6p11_pool11Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0097 : BasePool := (.leaf ⟨((-2615, -3248, 7136), (80,
    7511,
    3448), (-7840, 1160, -2345)), 2, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0098 : BasePool := (.leaf ⟨((-6985, 1616, -4112), (-3760,
    1865, 7120), (2320, 7888, -841)), 2, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0099 : BasePool := (.node gPool6p11_pool11Part0097
    gPool6p11_pool11Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0100 : BasePool := (.node gPool6p11_pool11Part0096
    gPool6p11_pool11Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0101 : BasePool := (.leaf ⟨((7295, 1964, 3352), (2260,
    3655,
    -7060), (-3160, 7148, 2689)), 2, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0102 : BasePool := (.leaf ⟨((4865, -5080, -4340), (2440,
    -3647, 7004), (-6220, -5404, -647)), 2, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0103 : BasePool := (.node gPool6p11_pool11Part0101
    gPool6p11_pool11Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0104 : BasePool := (.leaf ⟨((7865, -1540, 2020), (2020,
    7777, -1936), (-1540, 2336, 7777)), 2, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0105 : BasePool := (.leaf ⟨((5215, 6412, -16), (-6380,
    5191,
    812), (640, -500, 8225)), 2, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0106 : BasePool := (.node gPool6p11_pool11Part0104
    gPool6p11_pool11Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0107 : BasePool := (.node gPool6p11_pool11Part0103
    gPool6p11_pool11Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0108 : BasePool := (.node gPool6p11_pool11Part0100
    gPool6p11_pool11Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0109 : BasePool := (.leaf ⟨((6985, 3280, 2960), (4400,
    -4663, -5216), (-400, 5984, -5687)), 2, 6,
    2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0110 : BasePool := (.leaf ⟨((-575, 2104, -7972), (-2360,
    7615, 2180), (7900, 2428, 71)), 2, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0111 : BasePool := (.node gPool6p11_pool11Part0109
    gPool6p11_pool11Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0112 : BasePool := (.leaf ⟨((1865, 7280, -3440), (-3440,
    3913, 6416), (7280, -16, 3913)), 2, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0113 : BasePool := (.leaf ⟨((7465, 3256, -1408), (-440,
    4105, 7160), (3520, -6392, 3881)), 2, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0114 : BasePool := (.node gPool6p11_pool11Part0112
    gPool6p11_pool11Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0115 : BasePool := (.node gPool6p11_pool11Part0111
    gPool6p11_pool11Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0116 : BasePool := (.leaf ⟨((6185, -5032, 2176), (680,
    -2551, -7832), (5440, 6040, -1495)), 2, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0117 : BasePool := (.leaf ⟨((-5975, -1232, 5576), (-4400,
    -4151, -5632), (3640, -7040, 2345)), 2, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0118 : BasePool := (.node gPool6p11_pool11Part0116
    gPool6p11_pool11Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0119 : BasePool := (.leaf ⟨((-3455, -7316, 1688), (-4460,
    505, -6940), (6040, -3812, -4159)), 2, 6, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0120 : BasePool := (.leaf ⟨((4985, 6548, -764), (-3380,
    3361, 6752), (5660, -3760, 4705)), 2, 6, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0121 : BasePool := (.node gPool6p11_pool11Part0119
    gPool6p11_pool11Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0122 : BasePool := (.node gPool6p11_pool11Part0118
    gPool6p11_pool11Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0123 : BasePool := (.node gPool6p11_pool11Part0115
    gPool6p11_pool11Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0124 : BasePool := (.node gPool6p11_pool11Part0108
    gPool6p11_pool11Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0125 : BasePool := (.node gPool6p11_pool11Part0093
    gPool6p11_pool11Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0126 : BasePool := (.node gPool6p11_pool11Part0062
    gPool6p11_pool11Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0127 : BasePool := (.leaf ⟨((-6815, -2780, -3760), (-580,
    7097, -4196), (4640, -3196, -6047)), 2, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0128 : BasePool := (.leaf ⟨((-2335, -1180, 7840), (3140,
    7367,
    2044), (-7280, 3556, -1633)), 2, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0129 : BasePool := (.node gPool6p11_pool11Part0127
    gPool6p11_pool11Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0130 : BasePool := (.leaf ⟨((6985, -848, -4336), (-3280,
    4439, -6152), (2960, 6920, 3415)), 2, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0131 : BasePool := (.leaf ⟨((6905, 4508, 556), (-4540,
    6881,
    592), (-140, -800, 8225)), 2, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0132 : BasePool := (.node gPool6p11_pool11Part0130
    gPool6p11_pool11Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0133 : BasePool := (.node gPool6p11_pool11Part0129
    gPool6p11_pool11Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0134 : BasePool := (.leaf ⟨((385, -2132, 7976), (8020,
    -1799, -868), (1960, 7780, 1985)), 2, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0135 : BasePool := (.leaf ⟨((-5335, -1912, 6016), (6280,
    -809,
    5312), (-640, 8000, 1975)), 2, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0136 : BasePool := (.node gPool6p11_pool11Part0134
    gPool6p11_pool11Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0137 : BasePool := (.leaf ⟨((3265, 4900, -5800), (-6940,
    4487,
    -116), (3080, 4916, 5887)), 2, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0138 : BasePool := (.leaf ⟨((-1145, -4196, 7028), (6940,
    3265, 3080),
    (-4340, 6328, 3071)), 2, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0139 : BasePool := (.node gPool6p11_pool11Part0137
    gPool6p11_pool11Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0140 : BasePool := (.node gPool6p11_pool11Part0136
    gPool6p11_pool11Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0141 : BasePool := (.node gPool6p11_pool11Part0133
    gPool6p11_pool11Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0142 : BasePool := (.leaf ⟨((7745, -892, -2744),
    (1540, -5369, 6092), (-2440, -6220, -4865)), 2, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0143 : BasePool := (.leaf ⟨((2785, 4192, -6556),
    (-6320, 5281, 692), (4540, 4780, 4985)), 2, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0144 : BasePool := (.node gPool6p11_pool11Part0142
    gPool6p11_pool11Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0145 : BasePool := (.leaf ⟨((-2135, -7760, 1880),
    (4720, 343, 6776), (-6440, 2824, 4343)), 2, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0146 : BasePool := (.leaf ⟨((4865, 4340, 5080), (6220,
    -647, -5404), (-2440, 7004, -3647)), 2, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0147 : BasePool := (.node gPool6p11_pool11Part0145
    gPool6p11_pool11Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0148 : BasePool := (.node gPool6p11_pool11Part0144
    gPool6p11_pool11Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0149 : BasePool := (.leaf ⟨((-7105, -1816,
    -3812), (-1160, -6335, 5180), (-4060, 4988, 5191)), 2, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0150 : BasePool := (.leaf ⟨((-6335, -2564,
    -4648), (-3140, -4025, 6500), (-4280, 6748, 2111)), 2, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0151 : BasePool := (.node gPool6p11_pool11Part0149
    gPool6p11_pool11Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0152 : BasePool := (.leaf ⟨((377,
    7540, -3364), (6100, 2015, 5200), (5564, -2720, -5473)), 3, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0153 : BasePool := (.leaf ⟨((-5887, -1160,
    5684), (4280, -6335, 3140), (3916, 5180, 5113)), 3, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0154 : BasePool := (.node gPool6p11_pool11Part0152
    gPool6p11_pool11Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0155 : BasePool := (.node gPool6p11_pool11Part0151
    gPool6p11_pool11Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0156 : BasePool := (.node gPool6p11_pool11Part0148
    gPool6p11_pool11Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0157 : BasePool := (.node gPool6p11_pool11Part0141
    gPool6p11_pool11Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0158 : BasePool := (.leaf ⟨((-6391, 5080, -1288), (88,
    2135,
    7984), (5240, 6160, -1705)), 3, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0159 : BasePool := (.leaf ⟨((-7361, -1240, -3548),
    (-3352,
    5695, 4964), (1700, 5860, -5575)), 3, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0160 : BasePool := (.node gPool6p11_pool11Part0158
    gPool6p11_pool11Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0161 : BasePool := (.leaf ⟨((6215, -860, -5380), (-3356,
    5825, -4808), (4292, 5800, 4031)), 3, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0162 : BasePool := (.leaf ⟨((-319, 4060, -7192), (4508,
    -5945, -3556), (-6920, -4060, -1985)), 3, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0163 : BasePool := (.node gPool6p11_pool11Part0161
    gPool6p11_pool11Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0164 : BasePool := (.node gPool6p11_pool11Part0160
    gPool6p11_pool11Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0165 : BasePool := (.leaf ⟨((5887, 4280, 3916), (-1160,
    6335, -5180), (-5684, 3140, 5113)), 3, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0166 : BasePool := (.leaf ⟨((-8119, 640, -1408), (1408,
    -55,
    -8144), (-640, -8240, -55)), 3, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0167 : BasePool := (.node gPool6p11_pool11Part0165
    gPool6p11_pool11Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0168 : BasePool := (.leaf ⟨((6239, 4480, -3052), (-3248,
    6815, 3364), (4340, -1340, 6905)), 3, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0169 : BasePool := (.leaf ⟨((6313, 4400, 3016), (3760,
    -6985, 2320), (3784, -400, -7337)), 3, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0170 : BasePool := (.node gPool6p11_pool11Part0168
    gPool6p11_pool11Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0171 : BasePool := (.node gPool6p11_pool11Part0167
    gPool6p11_pool11Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0172 : BasePool := (.node gPool6p11_pool11Part0164
    gPool6p11_pool11Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0173 : BasePool := (.leaf ⟨((-577, -8060, 1736), (8060,
    -185, 1820), (-1736, 1820, 7873)), 3, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0174 : BasePool := (.leaf ⟨((2057, 4840, -6376), (680,
    -6665, -4840), (-7976, 680, -2057)), 3, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0175 : BasePool := (.node gPool6p11_pool11Part0173
    gPool6p11_pool11Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0176 : BasePool := (.leaf ⟨((-3079, -7580, 1172), (6628,
    -3265, -3704), (3860, -440, 7295)), 3, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0177 : BasePool := (.leaf ⟨((7105, 3740, 1960), (3364,
    -2695, -7052), (-2552, 6860, -3839)), 3, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0178 : BasePool := (.node gPool6p11_pool11Part0176
    gPool6p11_pool11Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0179 : BasePool := (.node gPool6p11_pool11Part0175
    gPool6p11_pool11Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0180 : BasePool := (.leaf ⟨((-4927, -5720, -3364),
    (-1880,
    -2815, 7540), (-6364, 5260, 377)), 3, 3, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0181 : BasePool := (.leaf ⟨((-2759, -1660, 7612), (412,
    -8095, -1616), (7780, -160, 2785)), 3, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0182 : BasePool := (.node gPool6p11_pool11Part0180
    gPool6p11_pool11Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0183 : BasePool := (.leaf ⟨((7361, 280, -3748), (-3752,
    65,
    -7364), (-220, 8260, 185)), 3, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0184 : BasePool := (.leaf ⟨((-5281, 2800, 5708), (-1792,
    -7775, 2156), (6100, 140, 5575)), 3, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0185 : BasePool := (.node gPool6p11_pool11Part0183
    gPool6p11_pool11Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0186 : BasePool := (.node gPool6p11_pool11Part0182
    gPool6p11_pool11Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0187 : BasePool := (.node gPool6p11_pool11Part0179
    gPool6p11_pool11Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0188 : BasePool := (.node gPool6p11_pool11Part0172
    gPool6p11_pool11Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0189 : BasePool := (.node gPool6p11_pool11Part0157
    gPool6p11_pool11Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0190 : BasePool := (.leaf ⟨((-4031, -5800, -4292),
    (-5608,
    -575, 6044),
    (-4540, 5860, -3655)), 3, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0191 : BasePool := (.leaf ⟨((7879, 1700, 1828), (2428,
    -6625, -4304), (580,
    4640, -6815)), 3, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0192 : BasePool := (.node gPool6p11_pool11Part0190
    gPool6p11_pool11Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0193 : BasePool := (.leaf ⟨((-6215, -5260, 1420), (3916,
    -2815, 6712),
    (-3788, 5720, 4609)), 3, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0194 : BasePool := (.leaf ⟨((-6337, 4060, 3416), (-1820,
    3335, -7340),
    (-4984, -6380, -1663)), 3, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0195 : BasePool := (.node gPool6p11_pool11Part0193
    gPool6p11_pool11Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0196 : BasePool := (.node gPool6p11_pool11Part0192
    gPool6p11_pool11Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0197 : BasePool := (.leaf ⟨((6337, 1820, 4984), (-4060,
    -3335, 6380), (3416, -7340, -1663)), 3, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0198 : BasePool := (.leaf ⟨((6601, -4960, -368), (1568,
    1495,
    7976), (-4720, -6440, 2135)), 3, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0199 : BasePool := (.node gPool6p11_pool11Part0197
    gPool6p11_pool11Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0200 : BasePool := (.leaf ⟨((8063, 1516, -1000), (-1684,
    4537, -6700), (-680, 6740, 4735)), 3, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0201 : BasePool := (.leaf ⟨((2687, 6184, -4780), (7816,
    -2113,
    1660), (20, -5060, -6535)), 3, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0202 : BasePool := (.node gPool6p11_pool11Part0200
    gPool6p11_pool11Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0203 : BasePool := (.node gPool6p11_pool11Part0199
    gPool6p11_pool11Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0204 : BasePool := (.node gPool6p11_pool11Part0196
    gPool6p11_pool11Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0205 : BasePool := (.leaf ⟨((4985, -6380,
    -1660), (5932, 5249, -2360), (2876, 232, 7745)), 3, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0206 : BasePool := (.leaf ⟨((7097, -4196, -580),
    (3196, 6047, -4640), (2780, 3760, 6815)), 3, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0207 : BasePool := (.node gPool6p11_pool11Part0205
    gPool6p11_pool11Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0208 : BasePool := (.leaf ⟨((-7175, 3500, 2140),
    (2572, 479, 7840), (3196, 7472, -1505)), 3, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0209 : BasePool := (.leaf ⟨((4025, 6100, 3860), (6412,
    -991, -5120), (-3316, 5488, -5215)), 3, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0210 : BasePool := (.node gPool6p11_pool11Part0208
    gPool6p11_pool11Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0211 : BasePool := (.node gPool6p11_pool11Part0207
    gPool6p11_pool11Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0212 : BasePool := (.leaf ⟨((5057, -476,
    -6520), (-1124, 8057, -1460), (6440, 1780, 4865)), 3, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0213 : BasePool := (.leaf ⟨((4577, 5764, -3760),
    (-164, -4423, -6980), (-6880, 3940, -2335)), 3, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0214 : BasePool := (.node gPool6p11_pool11Part0212
    gPool6p11_pool11Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0215 : BasePool := (.leaf ⟨((6985, -3280,
    -2960), (-848, 4439, -6920), (4336, 6152, 3415)), 3, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0216 : BasePool := (.leaf ⟨((5887, 5684, -1160),
    (-3916, 5113, 5180), (4280, -3140, 6335)), 3, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0217 : BasePool := (.node gPool6p11_pool11Part0215
    gPool6p11_pool11Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0218 : BasePool := (.node gPool6p11_pool11Part0214
    gPool6p11_pool11Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0219 : BasePool := (.node gPool6p11_pool11Part0211
    gPool6p11_pool11Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0220 : BasePool := (.node gPool6p11_pool11Part0204
    gPool6p11_pool11Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0221 : BasePool := (.leaf ⟨((-5975, 4400, 3640), (1232,
    -4151, 7040), (5576, 5632, 2345)), 3, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0222 : BasePool := (.leaf ⟨((3745, 7340, 640), (6092,
    -2681,
    -4900), (-4144, 2692, -6625)), 3, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0223 : BasePool := (.node gPool6p11_pool11Part0221
    gPool6p11_pool11Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0224 : BasePool := (.leaf ⟨((-2951, -4732, 6100), (7420,
    65,
    3640), (-2132, 6776, 4225)), 3, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0225 : BasePool := (.leaf ⟨((-7511, 3248, -1160), (-80,
    2615, 7840), (3448, 7136, -2345)), 3, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0226 : BasePool := (.node gPool6p11_pool11Part0224
    gPool6p11_pool11Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0227 : BasePool := (.node gPool6p11_pool11Part0223
    gPool6p11_pool11Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0228 : BasePool := (.leaf ⟨((511, 7052, -4280), (140,
    -4295,
    -7060), (-8248, 364, -385)), 3, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0229 : BasePool := (.leaf ⟨((-8033, 944, -1700), (-1856,
    -1567, 7900), (580, 8060, 1735)), 3, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0230 : BasePool := (.node gPool6p11_pool11Part0228
    gPool6p11_pool11Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0231 : BasePool := (.leaf ⟨((5281, 692, -6320), (-4780,
    -4985, -4540), (-4192, 6556, -2785)), 3, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0232 : BasePool := (.leaf ⟨((-575, -7972, 2104), (7900,
    71,
    2428), (-2360, 2180, 7615)), 3, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0233 : BasePool := (.node gPool6p11_pool11Part0231
    gPool6p11_pool11Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0234 : BasePool := (.node gPool6p11_pool11Part0230
    gPool6p11_pool11Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0235 : BasePool := (.node gPool6p11_pool11Part0227
    gPool6p11_pool11Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0236 : BasePool := (.leaf ⟨((4865, -1160, -6580), (-4120,
    5887, -4084), (5260, 5684, 2887)), 3, 5,
    7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0237 : BasePool := (.leaf ⟨((-7735, 2320, 1760), (2800,
    4553, 6304), (800, 6496, -5047)), 3, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0238 : BasePool := (.node gPool6p11_pool11Part0236
    gPool6p11_pool11Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0239 : BasePool := (.leaf ⟨((4735, 6152, 2836), (-6280,
    2689, 4652), (2540, -4820, 6215)), 3, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0240 : BasePool := (.leaf ⟨((-5545, -5456, 2792), (-3760,
    55, -7360), (4840, -6208, -2519)), 3, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0241 : BasePool := (.node gPool6p11_pool11Part0239
    gPool6p11_pool11Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0242 : BasePool := (.node gPool6p11_pool11Part0238
    gPool6p11_pool11Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0243 : BasePool := (.leaf ⟨((-3415, -2960, 6920), (-7120,
    -1193, -4024), (2440, -7624, -2057)), 3,
    5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0244 : BasePool := (.leaf ⟨((7105, -472, -4196), (1160,
    -7679, 2828), (-4060, -3020, -6535)), 3, 5,
    12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0245 : BasePool := (.node gPool6p11_pool11Part0243
    gPool6p11_pool11Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0246 : BasePool := (.leaf ⟨((-5825, -4168, -4124), (200,
    -5951, 5732), (-5860, 3940, 4295)), 3,
    5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0247 : BasePool := (.leaf ⟨((7615, -580, 3160), (3140,
    -377,
    -7636), (680, 8236, -127)), 3, 5, 17,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0248 : BasePool := (.node gPool6p11_pool11Part0246
    gPool6p11_pool11Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0249 : BasePool := (.node gPool6p11_pool11Part0245
    gPool6p11_pool11Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0250 : BasePool := (.node gPool6p11_pool11Part0242
    gPool6p11_pool11Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0251 : BasePool := (.node gPool6p11_pool11Part0235
    gPool6p11_pool11Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0252 : BasePool := (.node gPool6p11_pool11Part0220
    gPool6p11_pool11Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0253 : BasePool := (.node gPool6p11_pool11Part0189
    gPool6p11_pool11Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0254 : BasePool := (.node gPool6p11_pool11Part0126
    gPool6p11_pool11Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0255 : BasePool := (.leaf ⟨((4105, 6392, 3256),
    (7160, -3881, -1408), (440, 3520, -7465)), 3, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0256 : BasePool := (.leaf ⟨((6905, -1532, -4276), (860,
    -7199, 3968), (-4460, -3760, -5855)), 3, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0257 : BasePool := (.node gPool6p11_pool11Part0255
    gPool6p11_pool11Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0258 : BasePool := (.leaf ⟨((2425, 6404, -4628),
    (-5860, 4705, 3440), (5300, 2272, 5921)), 3, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0259 : BasePool := (.leaf ⟨((-2345, -7816, 1312), (1160,
    1015, 8120), (-7840, 2488, 809)), 3, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0260 : BasePool := (.node gPool6p11_pool11Part0258
    gPool6p11_pool11Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0261 : BasePool := (.node gPool6p11_pool11Part0257
    gPool6p11_pool11Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0262 : BasePool := (.leaf ⟨((-5945, -3556,
    -4508), (-4060, -1985, 6920), (-4060, 7192, -319)), 3, 5, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0263 : BasePool := (.leaf ⟨((-4865, -2956,
    5992), (5260, -6265, 1180), (4120, 4508, 5569)), 3, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0264 : BasePool := (.node gPool6p11_pool11Part0262
    gPool6p11_pool11Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0265 : BasePool := (.leaf ⟨((-4985, 6380,
    1660), (1100, -1247, 8096), (6500, 5104, -97)), 3, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0266 : BasePool := (.leaf ⟨((-6215, 3788, 3916),
    (1420, -4609, 6712), (5260, 5720, 2815)), 3, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0267 : BasePool := (.node gPool6p11_pool11Part0265
    gPool6p11_pool11Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0268 : BasePool := (.node gPool6p11_pool11Part0264
    gPool6p11_pool11Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0269 : BasePool := (.node gPool6p11_pool11Part0261
    gPool6p11_pool11Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0270 : BasePool := (.leaf ⟨((8135, -1340, -580), (-1180,
    -7967, 1856), (-860, -1744, -8033)), 3, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0271 : BasePool := (.leaf ⟨((4865, 4120, -5260), (1160,
    5887, 5684), (6580, -4084, 2887)), 3, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0272 : BasePool := (.node gPool6p11_pool11Part0270
    gPool6p11_pool11Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0273 : BasePool := (.leaf ⟨((5335, 5408, 3256), (-2080,
    -2519, 7592), (5960, -5720, -265)), 3, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0274 : BasePool := (.leaf ⟨((4735, 1736, -6548), (-5960,
    4865, -3020), (3220, 6452, 4039)), 3, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0275 : BasePool := (.node gPool6p11_pool11Part0273
    gPool6p11_pool11Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0276 : BasePool := (.node gPool6p11_pool11Part0272
    gPool6p11_pool11Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0277 : BasePool := (.leaf ⟨((-5215, -5996, -2272),
    (-4340,
    1145, 6940), (-4720, 5572, -3871)), 3, 6, 12,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0278 : BasePool := (.leaf ⟨((-505, -3812, 7316), (6940,
    -4159, -1688), (4460, 6040, 3455)), 3, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0279 : BasePool := (.node gPool6p11_pool11Part0277
    gPool6p11_pool11Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0280 : BasePool := (.leaf ⟨((-2335, -7280, 3140), (7840,
    -1633, 2044), (-1180, 3556, 7367)), 3, 6, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0281 : BasePool := (.leaf ⟨((7585, -640, 3220), (-3280,
    -1823, 7364), (140, -8036, -1927)), 3, 6, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0282 : BasePool := (.node gPool6p11_pool11Part0280
    gPool6p11_pool11Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0283 : BasePool := (.node gPool6p11_pool11Part0279
    gPool6p11_pool11Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0284 : BasePool := (.node gPool6p11_pool11Part0276
    gPool6p11_pool11Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0285 : BasePool := (.node gPool6p11_pool11Part0269
    gPool6p11_pool11Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0286 : BasePool := (.leaf ⟨((6985, -400, -4400), (2960,
    -5687, 5216),
    (-3280, -5984, -4663)), 3, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0287 : BasePool := (.leaf ⟨((-6335, -5308, -56), (2180,
    -2681, 7508),
    (-4840, 5740, 3455)), 3, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0288 : BasePool := (.node gPool6p11_pool11Part0286
    gPool6p11_pool11Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0289 : BasePool := (.leaf ⟨((8105, 88, 1616), (-1240,
    5641,
    5912),
    (-1040, -6040, 5545)), 3, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0290 : BasePool := (.leaf ⟨((5249, 5800, 2668), (4568,
    -5825, 3676), (4460,
    -860, -6905)), 4, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0291 : BasePool := (.node gPool6p11_pool11Part0289
    gPool6p11_pool11Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0292 : BasePool := (.node gPool6p11_pool11Part0288
    gPool6p11_pool11Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0293 : BasePool := (.leaf ⟨((2495, 6040, -5060), (7496,
    -3455, -428),
    (-2428, -4460, -6521)), 4, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0294 : BasePool := (.leaf ⟨((7415, 3640, 280), (2744,
    -5975,
    5008), (2408,
    -4400, -6569)), 4, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0295 : BasePool := (.node gPool6p11_pool11Part0293
    gPool6p11_pool11Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0296 : BasePool := (.leaf ⟨((5887, 1160, 5684), (-4280,
    6335, 3140), (-3916,
    -5180, 5113)), 4, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0297 : BasePool := (.leaf ⟨((-2785, -7760, 580), (-7424,
    2465, -2668), (2332, -1420,
    -7801)), 4, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0298 : BasePool := (.node gPool6p11_pool11Part0296
    gPool6p11_pool11Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0299 : BasePool := (.node gPool6p11_pool11Part0295
    gPool6p11_pool11Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0300 : BasePool := (.node gPool6p11_pool11Part0292
    gPool6p11_pool11Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0301 : BasePool := (.leaf ⟨((5825, 5860, -200), (-4124,
    4295,
    5732), (4168, -3940, 5951)), 4, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0302 : BasePool := (.leaf ⟨((265, 7160, -4120), (-1336,
    4105, 7048),
    (8152, 440, 1289)), 4, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0303 : BasePool := (.node gPool6p11_pool11Part0301
    gPool6p11_pool11Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0304 : BasePool := (.leaf ⟨((-7511, 1160, 3248), (-248,
    -7945, 2264),
    (3440, 1960, 7255)), 4, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0305 : BasePool := (.leaf ⟨((8063, 340, -1784), (20,
    -8135,
    -1460), (-1816,
    1420, -7937)), 4, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0306 : BasePool := (.node gPool6p11_pool11Part0304
    gPool6p11_pool11Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0307 : BasePool := (.node gPool6p11_pool11Part0303
    gPool6p11_pool11Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0308 : BasePool := (.leaf ⟨((-4343, -5800, -3976),
    (-4760,
    -1015,
    6680), (-5176, 5800, -2807)), 4, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0309 : BasePool := (.leaf ⟨((4873, 5240, 4136), (-6280,
    5335, 640),
    (-2264, -3520, 7127)), 4, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0310 : BasePool := (.node gPool6p11_pool11Part0308
    gPool6p11_pool11Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0311 : BasePool := (.leaf ⟨((7673, 1180, 2836), (-2300,
    7265,
    3200), (-2036, -3760, 7073)), 4, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0312 : BasePool := (.leaf ⟨((6391, -88, 5240), (-5080,
    -2135, 6160),
    (1288, -7984, -1705)), 4, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0313 : BasePool := (.node gPool6p11_pool11Part0311
    gPool6p11_pool11Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0314 : BasePool := (.node gPool6p11_pool11Part0310
    gPool6p11_pool11Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0315 : BasePool := (.node gPool6p11_pool11Part0307
    gPool6p11_pool11Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0316 : BasePool := (.node gPool6p11_pool11Part0300
    gPool6p11_pool11Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0317 : BasePool := (.node gPool6p11_pool11Part0285
    gPool6p11_pool11Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0318 : BasePool := (.leaf ⟨((3071,
    7672, -140), (6440, -2495, 4540), (4172, -1796, -6905)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0319 : BasePool := (.leaf ⟨((-6913, 4084,
    1960), (-1484, 1337, -8020), (-4280, -7060, -385)), 4, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0320 : BasePool := (.node gPool6p11_pool11Part0318
    gPool6p11_pool11Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0321 : BasePool := (.leaf ⟨((-6391,
    1288, 5080), (5240, 1705, 6160), (-88, 7984, -2135)), 4, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0322 : BasePool := (.leaf ⟨((-1889, -7648,
    -2500), (-7120, 2785, -3140), (3748, 1436, -7225)), 4, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0323 : BasePool := (.node gPool6p11_pool11Part0321
    gPool6p11_pool11Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0324 : BasePool := (.node gPool6p11_pool11Part0320
    gPool6p11_pool11Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0325 : BasePool := (.leaf ⟨((-7807, -2324, -1400),
    (-1876,
    1543, 7900), (-1960, 7780, -1985)), 4, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0326 : BasePool := (.leaf ⟨((4031, 7192, 580), (1240,
    -1345,
    8060), (7108, -3844, -1735)), 4, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0327 : BasePool := (.node gPool6p11_pool11Part0325
    gPool6p11_pool11Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0328 : BasePool := (.leaf ⟨((-3335, -5620, 5060), (-2668,
    6049, 4960), (-7076, 368, -4255)), 4, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0329 : BasePool := (.leaf ⟨((2135, 4720, -6440), (-368,
    -6601, -4960), (-7976, 1568, -1495)), 4, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0330 : BasePool := (.node gPool6p11_pool11Part0328
    gPool6p11_pool11Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0331 : BasePool := (.node gPool6p11_pool11Part0327
    gPool6p11_pool11Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0332 : BasePool := (.node gPool6p11_pool11Part0324
    gPool6p11_pool11Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0333 : BasePool := (.leaf ⟨((5663, 6016, 220), (16, 287,
    -8260), (-6020, 5660, 185)), 4, 4, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0334 : BasePool := (.leaf ⟨((-6215, 4292, 3356), (5380,
    4031, 4808), (860, 5800, -5825)), 4, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0335 : BasePool := (.node gPool6p11_pool11Part0333
    gPool6p11_pool11Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0336 : BasePool := (.leaf ⟨((3905, 5368, 4924), (5240,
    -5951, 2332), (5060, 2020, -6215)), 4, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0337 : BasePool := (.leaf ⟨((-2615, -7840, 80), (1120,
    -457,
    -8176), (7760, -2576, 1207)), 4, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0338 : BasePool := (.node gPool6p11_pool11Part0336
    gPool6p11_pool11Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0339 : BasePool := (.node gPool6p11_pool11Part0335
    gPool6p11_pool11Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0340 : BasePool := (.leaf ⟨((-185, -8140, -1420), (6740,
    673, -4736), (4780, -1264, 6623)), 4, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0341 : BasePool := (.leaf ⟨((-6815, 4292, 1856), (-3620,
    -6919, 2708), (2960, 1420, 7585)), 4, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0342 : BasePool := (.node gPool6p11_pool11Part0340
    gPool6p11_pool11Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0343 : BasePool := (.leaf ⟨((3335, 676, -7532), (-4060,
    7105, -1160), (6380, 4168, 3199)), 4, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0344 : BasePool := (.leaf ⟨((8225, 16, -812), (-640,
    5215,
    -6380), (500, 6412, 5191)), 4, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0345 : BasePool := (.node gPool6p11_pool11Part0343
    gPool6p11_pool11Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0346 : BasePool := (.node gPool6p11_pool11Part0342
    gPool6p11_pool11Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0347 : BasePool := (.node gPool6p11_pool11Part0339
    gPool6p11_pool11Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0348 : BasePool := (.node gPool6p11_pool11Part0332
    gPool6p11_pool11Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0349 : BasePool := (.leaf ⟨((-7105, 1816, -3812), (1160,
    -6335, -5180), (-4060, -4988, 5191)), 4,
    5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0350 : BasePool := (.leaf ⟨((-7265, 3716, -1312), (3940,
    6905, -2260), (80, -2612, -7841)), 4, 5, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0351 : BasePool := (.node gPool6p11_pool11Part0349
    gPool6p11_pool11Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0352 : BasePool := (.leaf ⟨((-4985, -5860, 3020), (2500,
    1823, 7664), (-6100, 5536, 673)), 4, 5, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0353 : BasePool := (.leaf ⟨((545, 6388, -5216), (7340,
    -2759, -2612), (-3760, -4460, -5855)), 4, 5, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0354 : BasePool := (.node gPool6p11_pool11Part0352
    gPool6p11_pool11Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0355 : BasePool := (.node gPool6p11_pool11Part0351
    gPool6p11_pool11Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0356 : BasePool := (.leaf ⟨((-8225, -592, -556), (800,
    -6881, -4508), (-140, -4540, 6905)),
    4, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0357 : BasePool := (.leaf ⟨((-7415, 3080, -1960), (-3640,
    -5897, 4504), (280, 4904, 6647)), 4, 5,
    19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0358 : BasePool := (.node gPool6p11_pool11Part0356
    gPool6p11_pool11Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0359 : BasePool := (.leaf ⟨((6815, -1856, -4292), (-2960,
    -7585, -1420), (-3620, 2708, -6919)),
    4, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0360 : BasePool := (.leaf ⟨((-3455, -7192, 2156), (4840,
    -319, 6692), (-5740, 4060, 4345)), 4, 6, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0361 : BasePool := (.node gPool6p11_pool11Part0359
    gPool6p11_pool11Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0362 : BasePool := (.node gPool6p11_pool11Part0358
    gPool6p11_pool11Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0363 : BasePool := (.node gPool6p11_pool11Part0355
    gPool6p11_pool11Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0364 : BasePool := (.leaf ⟨((-8135, -1396, 428), (340,
    545,
    8240), (-1420, 8128,
    -479)), 4, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0365 : BasePool := (.leaf ⟨((-4985, 3380, 5660), (1100,
    7423, -3464), (-6500, -1336,
    -4927)), 4, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0366 : BasePool := (.node gPool6p11_pool11Part0364
    gPool6p11_pool11Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0367 : BasePool := (.leaf ⟨((1015, 7928, -2104), (-8120,
    1271, 872), (1160, 1960,
    7945)), 4, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0368 : BasePool := (.leaf ⟨((3335, 4060, -6380), (7420,
    -3103, 1904), (-1460, -6496,
    -4897)), 4, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0369 : BasePool := (.node gPool6p11_pool11Part0367
    gPool6p11_pool11Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0370 : BasePool := (.node gPool6p11_pool11Part0366
    gPool6p11_pool11Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0371 : BasePool := (.leaf ⟨((7865, -692, -2444), (20,
    7969,
    -2192), (2540,
    2080, 7585)), 4, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0372 : BasePool := (.leaf ⟨((-7735, -2720, -1040), (-800,
    4823, -6664), (2800,
    -6136, -4777)), 4, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0373 : BasePool := (.node gPool6p11_pool11Part0371
    gPool6p11_pool11Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0374 : BasePool := (.leaf ⟨((7745, -2744, 892), (-2440,
    -4865, 6220),
    (-1540, -6092, -5369)), 4, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0375 : BasePool := (.leaf ⟨((8095, 848, 1436), (-160,
    -6689,
    4852), (1660,
    -4780, -6535)), 4, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0376 : BasePool := (.node gPool6p11_pool11Part0374
    gPool6p11_pool11Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0377 : BasePool := (.node gPool6p11_pool11Part0373
    gPool6p11_pool11Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0378 : BasePool := (.node gPool6p11_pool11Part0370
    gPool6p11_pool11Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0379 : BasePool := (.node gPool6p11_pool11Part0363
    gPool6p11_pool11Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0380 : BasePool := (.node gPool6p11_pool11Part0348
    gPool6p11_pool11Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0381 : BasePool := (.node gPool6p11_pool11Part0317
    gPool6p11_pool11Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0382 : BasePool := (.leaf ⟨((1705,
    8072, -496), (-7160, 1271, -3928), (-3760, 1240, 7255)), 4, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0383 : BasePool := (.leaf ⟨((3625, -5800,
    4640), (5800, -1015, -5800), (4640, 5800, 3625)), 4, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0384 : BasePool := (.node gPool6p11_pool11Part0382
    gPool6p11_pool11Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0385 : BasePool := (.leaf ⟨((-2349, 2610,
    7482), (-7830, 435, -2610), (-1218, -7830, 2349)), 0, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0386 : BasePool := (.leaf ⟨((6525, -5046, 522),
    (-4350, -6003, -3654), (2610, 2610, -7395)), 0, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0387 : BasePool := (.node gPool6p11_pool11Part0385
    gPool6p11_pool11Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0388 : BasePool := (.node gPool6p11_pool11Part0384
    gPool6p11_pool11Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0389 : BasePool := (.leaf ⟨((1015,
    -1160, -8120), (8120, -1015, 1160), (-1160, -8120, 1015)), 1, 0, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0390 : BasePool := (.leaf ⟨((6525, 5046,
    -522), (4350, -6003, -3654), (-2610, 2610, -7395)), 0, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0391 : BasePool := (.node gPool6p11_pool11Part0389
    gPool6p11_pool11Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0392 : BasePool := (.leaf ⟨((435, 2610,
    7830), (-7830, -2349, 1218), (2610, -7482, 2349)), 0, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0393 : BasePool := (.leaf ⟨((1827, -6786, 4350),
    (7830, 435, -2610), (1914, 4698, 6525)), 0, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0394 : BasePool := (.node gPool6p11_pool11Part0392
    gPool6p11_pool11Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0395 : BasePool := (.node gPool6p11_pool11Part0391
    gPool6p11_pool11Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0396 : BasePool := (.node gPool6p11_pool11Part0388
    gPool6p11_pool11Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0397 : BasePool := (.leaf ⟨((5985,
    4560, 3420), (-5472, 5985, 1596), (-1596, -3420, 7353)), 0, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0398 : BasePool := (.leaf ⟨((-855, 6840,
    -4560), (456, 4617, 6840), (8208, 456, -855)), 0, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0399 : BasePool := (.node gPool6p11_pool11Part0397
    gPool6p11_pool11Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0400 : BasePool := (.leaf ⟨((-2465, -7540,
    2320), (-7540, 1537, -3016), (2320, -3016, -7337)), 3, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0401 : BasePool := (.leaf ⟨((-855, -7752,
    2736), (6840, 855, 4560), (-4560, 2736, 6327)), 0, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0402 : BasePool := (.node gPool6p11_pool11Part0400
    gPool6p11_pool11Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0403 : BasePool := (.node gPool6p11_pool11Part0399
    gPool6p11_pool11Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0404 : BasePool := (.leaf ⟨((1805,
    -5890, 5510), (7486, 3325, 1102), (-3002, 4750, 6061)), 1, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0405 : BasePool := (.leaf ⟨((-3325, -3154,
    6878), (5890, -5795, 190), (4750, 4978, 4579)), 1, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0406 : BasePool := (.node gPool6p11_pool11Part0404
    gPool6p11_pool11Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0407 : BasePool := (.leaf ⟨((3555, -6990,
    -2610), (-1590, 2115, -7830), (7290, 3870, -435)), 0, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0408 : BasePool := (.leaf ⟨((1725, -6390, 4950),
    (7650, 2925, 1110), (-2610, 4350, 6525)), 0, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0409 : BasePool := (.node gPool6p11_pool11Part0407
    gPool6p11_pool11Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0410 : BasePool := (.node gPool6p11_pool11Part0406
    gPool6p11_pool11Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0411 : BasePool := (.node gPool6p11_pool11Part0403
    gPool6p11_pool11Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0412 : BasePool := (.node gPool6p11_pool11Part0396
    gPool6p11_pool11Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0413 : BasePool := (.leaf ⟨((2115, 1590, 7830), (6990,
    3555,
    -2610), (-3870, 7290, -435)), 0, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0414 : BasePool := (.leaf ⟨((-7615, -2180, 2360), (-3140,
    6335, -4280), (-680, -4840, -6665)), 3, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0415 : BasePool := (.node gPool6p11_pool11Part0413
    gPool6p11_pool11Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0416 : BasePool := (.leaf ⟨((1505, 2140, -7840), (4060,
    -7105, -1160), (-7040, -3640, -2345)), 3, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0417 : BasePool := (.leaf ⟨((5565, -990, -6030), (-4410,
    4995, -4890), (4230, 6510, 2835)), 0, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0418 : BasePool := (.node gPool6p11_pool11Part0416
    gPool6p11_pool11Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0419 : BasePool := (.node gPool6p11_pool11Part0415
    gPool6p11_pool11Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0420 : BasePool := (.leaf ⟨((-4365, -5970, -3690), (3270,
    2115, -7290), (6210, -5310, 1245)), 0, 0,
    9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0421 : BasePool := (.leaf ⟨((-3629, 5890, 4522), (4978,
    -1805, 6346), (5510, 5510, -2755)), 1, 3, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0422 : BasePool := (.node gPool6p11_pool11Part0420
    gPool6p11_pool11Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0423 : BasePool := (.leaf ⟨((185, -220, -8260), (-8140,
    1415, -220), (1420, 8140, -185)), 1, 0, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0424 : BasePool := (.leaf ⟨((-2695, -1540, -7660),
    (-6860,
    4345, 1540), (3740, 6860, -2695)), 1, 0, 6,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0425 : BasePool := (.node gPool6p11_pool11Part0423
    gPool6p11_pool11Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0426 : BasePool := (.node gPool6p11_pool11Part0422
    gPool6p11_pool11Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0427 : BasePool := (.node gPool6p11_pool11Part0419
    gPool6p11_pool11Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0428 : BasePool := (.leaf ⟨((-3265, -7580, 440), (-6940,
    2785, -3520), (3080, -1760,
    -7465)), 3, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0429 : BasePool := (.leaf ⟨((-6985, 3280, 2960), (-2960,
    -7585, 1420), (3280, 140, 7585)),
    3, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0430 : BasePool := (.node gPool6p11_pool11Part0428
    gPool6p11_pool11Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0431 : BasePool := (.leaf ⟨((-5575, 5860, -1700), (-140,
    -2425, -7900), (-6100, -5300,
    1735)), 4, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0432 : BasePool := (.leaf ⟨((-1025, 140, -8200), (-8140,
    -1025, 1000), (-1000, 8200, 265)),
    4, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0433 : BasePool := (.node gPool6p11_pool11Part0431
    gPool6p11_pool11Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0434 : BasePool := (.node gPool6p11_pool11Part0430
    gPool6p11_pool11Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0435 : BasePool := (.leaf ⟨((-189, 4230, -7098), (7530,
    -2835, -1890), (-3402,
    -6510, -3789)), 0, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0436 : BasePool := (.leaf ⟨((-7155, 3210, -2610), (4122,
    5085, -5046), (-354,
    -5670, -6003)), 0, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0437 : BasePool := (.node gPool6p11_pool11Part0435
    gPool6p11_pool11Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0438 : BasePool := (.leaf ⟨((-2979, -3378, 6930), (-4878,
    6579, 1110),
    (-5970, -3690, -4365)), 0, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0439 : BasePool := (.leaf ⟨((7395, -2286, -2898), (-2610,
    -7827, -486),
    (-2610, 1350, -7725)), 0, 5, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0440 : BasePool := (.node gPool6p11_pool11Part0438
    gPool6p11_pool11Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0441 : BasePool := (.node gPool6p11_pool11Part0437
    gPool6p11_pool11Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0442 : BasePool := (.node gPool6p11_pool11Part0434
    gPool6p11_pool11Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0443 : BasePool := (.node gPool6p11_pool11Part0427
    gPool6p11_pool11Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0444 : BasePool := (.node gPool6p11_pool11Part0412
    gPool6p11_pool11Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0445 : BasePool := (.leaf ⟨((-7265,
    -1180, 3760), (-3940, 2335, -6880), (-80, -7840, -2615)), 3, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0446 : BasePool := (.leaf ⟨((2815, -5260,
    5720), (-3020, 4865, 5960), (-7160, -4120, -265)), 4, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0447 : BasePool := (.node gPool6p11_pool11Part0445
    gPool6p11_pool11Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0448 : BasePool := (.leaf ⟨((3335, 580,
    7540), (-1460, 8135, 20), (-7420, -1340, 3385)), 4, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0449 : BasePool := (.leaf ⟨((-2465, -1420, 7760),
    (7540, -2815, 1880), (2320, 7640, 2135)), 4, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0450 : BasePool := (.node gPool6p11_pool11Part0448
    gPool6p11_pool11Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0451 : BasePool := (.node gPool6p11_pool11Part0447
    gPool6p11_pool11Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0452 : BasePool := (.leaf ⟨((-1015,
    -6440, 5080), (8120, -65, 1540), (-1160, 5180, 6335)), 4, 0, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0453 : BasePool := (.leaf ⟨((-4995, 990,
    6510), (6558, 1485, 4806), (-594, 8070, -1683)), 0, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0454 : BasePool := (.node gPool6p11_pool11Part0452
    gPool6p11_pool11Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0455 : BasePool := (.leaf ⟨((1827, 4350,
    -6786), (4014, -6525, -3102), (-6990, -2610, -3555)), 0, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0456 : BasePool := (.leaf ⟨((-2211, 6030,
    -5202), (-990, -5565, -6030), (-7902, -990, 2211)), 0, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0457 : BasePool := (.node gPool6p11_pool11Part0455
    gPool6p11_pool11Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0458 : BasePool := (.node gPool6p11_pool11Part0454
    gPool6p11_pool11Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0459 : BasePool := (.node gPool6p11_pool11Part0451
    gPool6p11_pool11Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0460 : BasePool := (.leaf ⟨((-7389, 90, 3702), (-2730,
    -5715, -5310), (2502, -5970, 5139)), 0, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0461 : BasePool := (.leaf ⟨((-4365, -6990, -630), (4878,
    -3555, 5646), (-5046, 2610, 6003)), 0, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0462 : BasePool := (.node gPool6p11_pool11Part0460
    gPool6p11_pool11Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0463 : BasePool := (.leaf ⟨((-3357, 5970, 4626), (6174,
    5085, -2082), (-4350, 2610, -6525)), 0, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0464 : BasePool := (.leaf ⟨((-4323, -6786, -1890),
    (-3870,
    435, 7290), (-5886, 4698, -3405)), 0, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0465 : BasePool := (.node gPool6p11_pool11Part0463
    gPool6p11_pool11Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0466 : BasePool := (.node gPool6p11_pool11Part0462
    gPool6p11_pool11Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0467 : BasePool := (.leaf ⟨((-1827, -1914, -7830), (7830,
    1485, -2190), (1914, -7902, 1485)), 0, 4,
    15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0468 : BasePool := (.leaf ⟨((6525, 4350, -2610), (4014,
    -1827, 6990), (3102, -6786, -3555)), 0, 4, 20,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0469 : BasePool := (.node gPool6p11_pool11Part0467
    gPool6p11_pool11Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0470 : BasePool := (.leaf ⟨((2541, -738, 7830), (-7038,
    3459, 2610), (-3510, -7470, 435)), 0, 4, 20,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0471 : BasePool := (.leaf ⟨((-7725, 2934, 162), (2250,
    5613,
    5634), (1890, 5310, -6045)), 0, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0472 : BasePool := (.node gPool6p11_pool11Part0470
    gPool6p11_pool11Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0473 : BasePool := (.node gPool6p11_pool11Part0469
    gPool6p11_pool11Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0474 : BasePool := (.node gPool6p11_pool11Part0466
    gPool6p11_pool11Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0475 : BasePool := (.node gPool6p11_pool11Part0459
    gPool6p11_pool11Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0476 : BasePool := (.leaf ⟨((5235, 270, -6390), (4050,
    -6531, 3042), (-4950, -5058,
    -4269)), 0, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0477 : BasePool := (.leaf ⟨((-1245, 522, 8154), (-3690,
    -7395, -90), (7290, -3654,
    1347)), 0, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0478 : BasePool := (.node gPool6p11_pool11Part0476
    gPool6p11_pool11Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0479 : BasePool := (.leaf ⟨((7395, -2898, -2286), (2610,
    7725, -1350), (2610, 486,
    7827)), 0, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0480 : BasePool := (.leaf ⟨((6525, -3294, -3858), (-4350,
    -6867, -1494), (-2610, 3210,
    -7155)), 0, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0481 : BasePool := (.node gPool6p11_pool11Part0479
    gPool6p11_pool11Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0482 : BasePool := (.node gPool6p11_pool11Part0478
    gPool6p11_pool11Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0483 : BasePool := (.leaf ⟨((-2835, 1890, 7530), (-6510,
    3789, -3402),
    (-4230, -7098, 189)), 0, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0484 : BasePool := (.leaf ⟨((-2835, -522, 7746), (-4890,
    6525, -1350),
    (-6030, -5046, -2547)), 0, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0485 : BasePool := (.node gPool6p11_pool11Part0483
    gPool6p11_pool11Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0486 : BasePool := (.leaf ⟨((-6045, 3114, 4698), (-4410,
    1677,
    -6786), (-3510, -7470, 435)), 0, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0487 : BasePool := (.leaf ⟨((435, -3510, -7470), (7830,
    2541, -738),
    (2610, -7038, 3459)), 0, 6, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0488 : BasePool := (.node gPool6p11_pool11Part0486
    gPool6p11_pool11Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0489 : BasePool := (.node gPool6p11_pool11Part0485
    gPool6p11_pool11Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0490 : BasePool := (.node gPool6p11_pool11Part0482
    gPool6p11_pool11Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0491 : BasePool := (.leaf ⟨((5575, 5860, -1700),
    (4964, -5695, -3352), (-3548, 1240, -7361)), 1, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0492 : BasePool := (.leaf ⟨((3361, 3760, -6548),
    (6752, -4705, 764), (-3380, -5660, -4985)), 1, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0493 : BasePool := (.node gPool6p11_pool11Part0491
    gPool6p11_pool11Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0494 : BasePool := (.leaf ⟨((-7511, -2552,
    2320), (3080, -7465, 1760), (1552, 2464, 7735)), 1, 4, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0495 : BasePool := (.leaf ⟨((-7105, -4060, 1160),
    (3812, -5191, 5180), (-1816, 4988, 6335)), 1, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0496 : BasePool := (.node gPool6p11_pool11Part0494
    gPool6p11_pool11Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0497 : BasePool := (.node gPool6p11_pool11Part0493
    gPool6p11_pool11Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0498 : BasePool := (.leaf ⟨((4871, -2428,
    -6220), (-1180, 7265, -3760), (6572, 3104, 3935)), 1, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0499 : BasePool := (.leaf ⟨((-5215, -6412, -16),
    (6380, -5191, 812), (-640, 500, 8225)), 1, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0500 : BasePool := (.node gPool6p11_pool11Part0498
    gPool6p11_pool11Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0501 : BasePool := (.leaf ⟨((7175, 3812, -1516),
    (-4100, 6559, -2912), (-140, 3280, 7585)), 1, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0502 : BasePool := (.leaf ⟨((2425, 4852, -6236), (5300,
    3839, 5048), (5860, -5480, -1985)), 1, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0503 : BasePool := (.node gPool6p11_pool11Part0501
    gPool6p11_pool11Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0504 : BasePool := (.node gPool6p11_pool11Part0500
    gPool6p11_pool11Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0505 : BasePool := (.node gPool6p11_pool11Part0497
    gPool6p11_pool11Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0506 : BasePool := (.node gPool6p11_pool11Part0490
    gPool6p11_pool11Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0507 : BasePool := (.node gPool6p11_pool11Part0475
    gPool6p11_pool11Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0508 : BasePool := (.node gPool6p11_pool11Part0444
    gPool6p11_pool11Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0509 : BasePool := (.node gPool6p11_pool11Part0381
    gPool6p11_pool11Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p11_pool11Part0510 : BasePool := (.node gPool6p11_pool11Part0254
    gPool6p11_pool11Part0509)

/-- Generated certificate root. -/
noncomputable def pool11 : BasePool := gPool6p11_pool11Part0510

theorem pool11_ok : poolValid 19 29 dirs19 dirs29 pool11 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
