/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p76 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool76` for the quad geo pool6p76 case. -/
noncomputable abbrev gPool6p76_pool76Part0000 : BasePool := (.leaf ⟨((7673, -1340, -2764), (2180,
    7615, 2360), (2164, -2920, 7423)), 3, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0001 : BasePool := (.leaf ⟨((-4031, -5800, -4292),
    (-4808,
    5825,
    -3356), (5380, 860, -6215)), 3, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0002 : BasePool := (.node gPool6p76_pool76Part0000
    gPool6p76_pool76Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0003 : BasePool := (.leaf ⟨((1375, -4564, -6752), (-6860,
    -4345, 1540), (-4400, 5348, -4511)), 3, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0004 : BasePool := (.leaf ⟨((8135, -1268, -724), (-20,
    4001,
    -7232), (1460, 7120, 3935)), 3, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0005 : BasePool := (.node gPool6p76_pool76Part0003
    gPool6p76_pool76Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0006 : BasePool := (.node gPool6p76_pool76Part0002
    gPool6p76_pool76Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0007 : BasePool := (.leaf ⟨((-1799, -1780, 7868),
    (6668, -4865, 424), (4540, 6440, 2495)), 4, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0008 : BasePool := (.leaf ⟨((7081, -3760, -2008), (4208,
    5545, 4456), (-680, -4840, 6665)), 4, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0009 : BasePool := (.node gPool6p76_pool76Part0007
    gPool6p76_pool76Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0010 : BasePool := (.leaf ⟨((8191, 1100, -88), (1012,
    -7225, 3884), (440, -3860, -7295)), 4, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0011 : BasePool := (.leaf ⟨((8063, -20, 1816), (340,
    8135,
    -1420), (-1784, 1460, 7937)), 4, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0012 : BasePool := (.node gPool6p76_pool76Part0010
    gPool6p76_pool76Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0013 : BasePool := (.node gPool6p76_pool76Part0009
    gPool6p76_pool76Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0014 : BasePool := (.node gPool6p76_pool76Part0006
    gPool6p76_pool76Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0015 : BasePool := (.leaf ⟨((-5825, -3676,
    4568), (860, -6905, -4460), (5800, -2668, 5249)), 4, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0016 : BasePool := (.leaf ⟨((-2783, 6160, -4756),
    (640, 5215, 6380), (7756, 1780, -2233)), 2, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0017 : BasePool := (.node gPool6p76_pool76Part0015
    gPool6p76_pool76Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0018 : BasePool := (.leaf ⟨((3913, 3440, -6416),
    (-7280, 1865, -3440), (16, 7280, 3913)), 3, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0019 : BasePool := (.leaf ⟨((2695, 7108, 3244), (1540,
    2881, -7592), (-7660, 3080, -385)), 1, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0020 : BasePool := (.node gPool6p76_pool76Part0018
    gPool6p76_pool76Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0021 : BasePool := (.node gPool6p76_pool76Part0017
    gPool6p76_pool76Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0022 : BasePool := (.leaf ⟨((4985, 6556, 692),
    (-4540, 2785, 6320), (4780, -4192, 5281)), 3, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0023 : BasePool := (.leaf ⟨((545, 4672, -6796), (-3760,
    -5921, -4372), (-7340, 3380, 1735)), 3, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0024 : BasePool := (.node gPool6p76_pool76Part0022
    gPool6p76_pool76Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0025 : BasePool := (.leaf ⟨((-265, 8200, 1000), (5960,
    -503, 5704), (5720, 904, -5897)), 4, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0026 : BasePool := (.leaf ⟨((-7895, 1336, -2048), (2360,
    5975,
    -5200), (640, -5552, -6089)), 1, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0027 : BasePool := (.node gPool6p76_pool76Part0025
    gPool6p76_pool76Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0028 : BasePool := (.node gPool6p76_pool76Part0024
    gPool6p76_pool76Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0029 : BasePool := (.node gPool6p76_pool76Part0021
    gPool6p76_pool76Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0030 : BasePool := (.node gPool6p76_pool76Part0014
    gPool6p76_pool76Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0031 : BasePool := (.leaf ⟨((7481,
    3500, -308), (-308, 1375, 8144), (3500, -7360, 1375)), 2, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0032 : BasePool := (.leaf ⟨((-4295, -5860,
    3940), (-4348, -1439, -6880), (5564, -5648, -2335)), 3, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0033 : BasePool := (.node gPool6p76_pool76Part0031
    gPool6p76_pool76Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0034 : BasePool := (.leaf ⟨((2785,
    6980, -3440), (-3812, 4409, 5860), (6784, -388, 4705)), 3, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0035 : BasePool := (.leaf ⟨((2689, -3160,
    -7148), (3352, 7295, -1964), (7060, -2260, 3655)), 3, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0036 : BasePool := (.node gPool6p76_pool76Part0034
    gPool6p76_pool76Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0037 : BasePool := (.node gPool6p76_pool76Part0033
    gPool6p76_pool76Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0038 : BasePool := (.leaf ⟨((-6983, 4340, 844), (3860,
    5215,
    5120), (2156, 4720, -6433)), 3, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0039 : BasePool := (.leaf ⟨((7673,
    -2836, 1180), (-2036, -7073, -3760), (2300, 3200, -7265)), 2, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0040 : BasePool := (.node gPool6p76_pool76Part0038
    gPool6p76_pool76Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0041 : BasePool := (.leaf ⟨((-65, 8260, -280), (7364,
    185,
    3748), (3752, -220, -7361)), 2, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0042 : BasePool := (.leaf ⟨((-1535,
    4984, -6412), (4760, -4735, -4820), (-6580, -4588, -1991)), 2, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0043 : BasePool := (.node gPool6p76_pool76Part0041
    gPool6p76_pool76Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0044 : BasePool := (.node gPool6p76_pool76Part0040
    gPool6p76_pool76Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0045 : BasePool := (.node gPool6p76_pool76Part0037
    gPool6p76_pool76Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0046 : BasePool := (.leaf ⟨((-1535, -6412, 4984), (-6580,
    -1991, -4588), (4760, -4820, -4735)), 3, 5, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0047 : BasePool := (.leaf ⟨((6905, 1340, 4340), (-1988,
    -6209, 5080), (4084, -5288, -4865)), 1, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0048 : BasePool := (.node gPool6p76_pool76Part0046
    gPool6p76_pool76Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0049 : BasePool := (.leaf ⟨((-4423, 6980, 164), (-3940,
    -2335, -6880), (-5764, -3760, 4577)), 1, 3, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0050 : BasePool := (.leaf ⟨((-3335, 4060, 6380), (-676,
    -7105, 4168), (7532, 1160, 3199)), 2, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0051 : BasePool := (.node gPool6p76_pool76Part0049
    gPool6p76_pool76Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0052 : BasePool := (.node gPool6p76_pool76Part0048
    gPool6p76_pool76Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0053 : BasePool := (.leaf ⟨((-5695, 5660, 1960), (2524,
    -185, 7868), (5432, 6020, -1601)), 2, 3,
    19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0054 : BasePool := (.leaf ⟨((7775, -140, -2800), (-2324,
    4295, -6668), (1568, 7060, 4001)), 3, 3, 9,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0055 : BasePool := (.node gPool6p76_pool76Part0053
    gPool6p76_pool76Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0056 : BasePool := (.leaf ⟨((-1849, -5660, -5732), (6268,
    -4705, 2624), (-5060, -3760, 5345)), 4, 2,
    6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0057 : BasePool := (.leaf ⟨((2465, 7540, 2320), (5524,
    -3385, 5132), (5632, 20, -6049)), 4, 2, 16,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0058 : BasePool := (.node gPool6p76_pool76Part0056
    gPool6p76_pool76Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0059 : BasePool := (.node gPool6p76_pool76Part0055
    gPool6p76_pool76Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0060 : BasePool := (.node gPool6p76_pool76Part0052
    gPool6p76_pool76Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0061 : BasePool := (.node gPool6p76_pool76Part0045
    gPool6p76_pool76Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0062 : BasePool := (.node gPool6p76_pool76Part0030
    gPool6p76_pool76Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0063 : BasePool := (.leaf ⟨((-1799, 1780, -7868), (-6668,
    -4865,
    424), (-4540, 6440, 2495)), 1, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0064 : BasePool := (.leaf ⟨((2519, 4840, -6208), (-2792,
    -5545, -5456),
    (-7360, 3760, -55)), 3, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0065 : BasePool := (.node gPool6p76_pool76Part0063
    gPool6p76_pool76Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0066 : BasePool := (.leaf ⟨((3745, -4916, 5488), (-340,
    -6265, -5380),
    (7360, 2212, -3041)), 1, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0067 : BasePool := (.leaf ⟨((2785, -6940, -3520), (5956,
    -505, 5708),
    (-5008, -4460, 4831)), 4, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0068 : BasePool := (.node gPool6p76_pool76Part0066
    gPool6p76_pool76Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0069 : BasePool := (.node gPool6p76_pool76Part0065
    gPool6p76_pool76Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0070 : BasePool := (.leaf ⟨((-4985, -5660, -3380),
    (-4780,
    185, 6740), (-4540, 6020, -3385)), 1, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0071 : BasePool := (.leaf ⟨((3335, 4060, -6380), (4780,
    -6535,
    -1660), (-5860, -3020, -4985)), 4, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0072 : BasePool := (.node gPool6p76_pool76Part0070
    gPool6p76_pool76Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0073 : BasePool := (.leaf ⟨((-1985, -5480, 5860), (-5048,
    -3839, -5300), (6236, -4852, -2425)), 1, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0074 : BasePool := (.leaf ⟨((7295, 3860, 440), (-1172,
    3079,
    -7580), (-3704, 6628, 3265)), 1, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0075 : BasePool := (.node gPool6p76_pool76Part0073
    gPool6p76_pool76Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0076 : BasePool := (.node gPool6p76_pool76Part0072
    gPool6p76_pool76Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0077 : BasePool := (.node gPool6p76_pool76Part0069
    gPool6p76_pool76Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0078 : BasePool := (.leaf ⟨((2593, 7024,
    -3500), (5824, -4193, -4100), (-5260, -1180, -6265)), 1, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0079 : BasePool := (.leaf ⟨((-4729, -5572,
    3860), (5180, 65, 6440), (-4372, 6104, 3455)), 1, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0080 : BasePool := (.node gPool6p76_pool76Part0078
    gPool6p76_pool76Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0081 : BasePool := (.leaf ⟨((-4279, -6160,
    -3472), (3472, 1705, -7304), (6160, -5240, 1705)), 1, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0082 : BasePool := (.leaf ⟨((6185, -160, 5480),
    (1504, -7895, -1928), (5272, 2440, -5879)), 1, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0083 : BasePool := (.node gPool6p76_pool76Part0081
    gPool6p76_pool76Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0084 : BasePool := (.node gPool6p76_pool76Part0080
    gPool6p76_pool76Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0085 : BasePool := (.leaf ⟨((-7775,
    -140, 2800), (-2156, 5575, -5708), (-1792, -6100, -5281)), 1, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0086 : BasePool := (.leaf ⟨((8095, 1660,
    160), (-1436, 6535, 4852), (848, -4780, 6689)), 1, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0087 : BasePool := (.node gPool6p76_pool76Part0085
    gPool6p76_pool76Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0088 : BasePool := (.leaf ⟨((-2345, -1160,
    7840), (-7816, -1015, -2488), (1312, -8120, -809)), 1, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0089 : BasePool := (.leaf ⟨((-2887, 2540,
    7316), (-6700, -4735, -1000), (3884, -6280, 3713)), 1, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0090 : BasePool := (.node gPool6p76_pool76Part0088
    gPool6p76_pool76Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0091 : BasePool := (.node gPool6p76_pool76Part0087
    gPool6p76_pool76Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0092 : BasePool := (.node gPool6p76_pool76Part0084
    gPool6p76_pool76Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0093 : BasePool := (.node gPool6p76_pool76Part0077
    gPool6p76_pool76Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0094 : BasePool := (.leaf ⟨((1721, 3620, -7228), (-7972,
    1985, -904), (1340, 7160, 3905)), 1, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0095 : BasePool := (.leaf ⟨((-5945, 4060, 4060), (-3556,
    1985, -7192), (-4508, -6920, 319)), 1, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0096 : BasePool := (.node gPool6p76_pool76Part0094
    gPool6p76_pool76Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0097 : BasePool := (.leaf ⟨((3193, 5860, 4876), (4540,
    2785,
    -6320), (-6124, 5120, -2143)), 1, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0098 : BasePool := (.leaf ⟨((-6697, 896, 4760), (-896,
    7753,
    -2720), (-4760, -2720, -6185)), 1, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0099 : BasePool := (.node gPool6p76_pool76Part0097
    gPool6p76_pool76Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0100 : BasePool := (.node gPool6p76_pool76Part0096
    gPool6p76_pool76Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0101 : BasePool := (.leaf ⟨((-4025, -6500, -3140), (572,
    -3871, 7280), (-7196, 3328, 2335)), 1, 4,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0102 : BasePool := (.leaf ⟨((-7241, -2912, -2720), (2720,
    -7735, 1040), (-2912, 16, 7735)), 1, 4, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0103 : BasePool := (.node gPool6p76_pool76Part0101
    gPool6p76_pool76Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0104 : BasePool := (.leaf ⟨((-3655, -2428, 7004), (5860,
    -5729, 1072), (4540, 5440, 4255)), 1, 6, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0105 : BasePool := (.leaf ⟨((7615, -3140, -680), (580,
    -377,
    8236), (-3160, -7636, -127)), 1, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0106 : BasePool := (.node gPool6p76_pool76Part0104
    gPool6p76_pool76Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0107 : BasePool := (.node gPool6p76_pool76Part0103
    gPool6p76_pool76Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0108 : BasePool := (.node gPool6p76_pool76Part0100
    gPool6p76_pool76Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0109 : BasePool := (.leaf ⟨((-4735, -4984, -4588), (4760,
    1535, -6580), (4820, -6412,
    1991)), 1, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0110 : BasePool := (.leaf ⟨((3385, 5524, -5132), (-7540,
    2465, -2320), (-20, 5632, 6049)),
    1, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0111 : BasePool := (.node gPool6p76_pool76Part0109
    gPool6p76_pool76Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0112 : BasePool := (.leaf ⟨((7039, -2348, -3640), (-3500,
    -7175, -2140), (-2552, 3364,
    -7105)), 2, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0113 : BasePool := (.leaf ⟨((6185, 4760, -2720), (-3944,
    1015, -7192), (-3808, 6680,
    3031)), 2, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0114 : BasePool := (.node gPool6p76_pool76Part0112
    gPool6p76_pool76Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0115 : BasePool := (.node gPool6p76_pool76Part0111
    gPool6p76_pool76Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0116 : BasePool := (.leaf ⟨((-7127, 1000, 4064), (4120,
    265,
    7160), (736,
    8200, -727)), 2, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0117 : BasePool := (.leaf ⟨((-545, 340, 8240), (-1396,
    8135,
    -428), (-8128, -1420,
    -479)), 2, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0118 : BasePool := (.node gPool6p76_pool76Part0116
    gPool6p76_pool76Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0119 : BasePool := (.leaf ⟨((8033, -580, -1856), (-1700,
    1735, -7900), (944, 8060,
    1567)), 2, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0120 : BasePool := (.leaf ⟨((2519, 5720, -5408), (-7592,
    265, -3256), (-2080, 5960,
    5335)), 2, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0121 : BasePool := (.node gPool6p76_pool76Part0119
    gPool6p76_pool76Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0122 : BasePool := (.node gPool6p76_pool76Part0118
    gPool6p76_pool76Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0123 : BasePool := (.node gPool6p76_pool76Part0115
    gPool6p76_pool76Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0124 : BasePool := (.node gPool6p76_pool76Part0108
    gPool6p76_pool76Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0125 : BasePool := (.node gPool6p76_pool76Part0093
    gPool6p76_pool76Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0126 : BasePool := (.node gPool6p76_pool76Part0062
    gPool6p76_pool76Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0127 : BasePool := (.leaf ⟨((-7393, -2320,
    -2876), (3520, -2465, -7060), (1124, -7540, 3193)), 2, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0128 : BasePool := (.leaf ⟨((-6535, -4060,
    -3020), (-4196, 7105, -472), (2828, 1160, -7679)), 2, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0129 : BasePool := (.node gPool6p76_pool76Part0127
    gPool6p76_pool76Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0130 : BasePool := (.leaf ⟨((-2785, 3140,
    7120), (-6940, -4423, -764), (3520, -6236, 4127)), 2, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0131 : BasePool := (.leaf ⟨((-4865, 4084,
    5288), (-4340, -6905, 1340), (5080, -1988, 6209)), 2, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0132 : BasePool := (.node gPool6p76_pool76Part0130
    gPool6p76_pool76Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0133 : BasePool := (.node gPool6p76_pool76Part0129
    gPool6p76_pool76Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0134 : BasePool := (.leaf ⟨((6215, -2836, -4652), (-2540,
    4735, -6280), (4820, 6152, 2689)), 2, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0135 : BasePool := (.leaf ⟨((4673, 5764, -3640), (-2236,
    -2873, -7420), (-6440, 5180, -65)), 3, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0136 : BasePool := (.node gPool6p76_pool76Part0134
    gPool6p76_pool76Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0137 : BasePool := (.leaf ⟨((-3625, -7400, -640), (7192,
    -3319, -2360), (1856, -1592, 7895)), 3, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0138 : BasePool := (.leaf ⟨((4663, 5984, 3280), (5216,
    -5687, 2960), (4400, 400, -6985)), 3, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0139 : BasePool := (.node gPool6p76_pool76Part0137
    gPool6p76_pool76Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0140 : BasePool := (.node gPool6p76_pool76Part0136
    gPool6p76_pool76Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0141 : BasePool := (.node gPool6p76_pool76Part0133
    gPool6p76_pool76Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0142 : BasePool := (.leaf ⟨((-4423, -6380, -2836),
    (-1420,
    -2465, 7760), (-6836, 4640, 223)), 3, 3,
    1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0143 : BasePool := (.leaf ⟨((-7945, 1960, 1160), (2264,
    7255, 3248), (-248, 3440, -7511)), 3, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0144 : BasePool := (.node gPool6p76_pool76Part0142
    gPool6p76_pool76Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0145 : BasePool := (.leaf ⟨((7801, -2668, 580), (2260,
    7295,
    3160), (-1532, -2824, 7615)), 3, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0146 : BasePool := (.leaf ⟨((-8159, 812, -1040), (140,
    -5945, -5740), (-1312, -5684, 5855)), 3, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0147 : BasePool := (.node gPool6p76_pool76Part0145
    gPool6p76_pool76Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0148 : BasePool := (.node gPool6p76_pool76Part0144
    gPool6p76_pool76Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0149 : BasePool := (.leaf ⟨((7615, -2104, 2428), (-2360,
    575, 7900), (-2180, -7972, -71)), 3, 5, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0150 : BasePool := (.leaf ⟨((8225, 784, 212), (-640,
    7585,
    -3220), (-500, 3188, 7609)), 3, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0151 : BasePool := (.node gPool6p76_pool76Part0149
    gPool6p76_pool76Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0152 : BasePool := (.leaf ⟨((6727, -4540, -1564), (4060,
    6815, -2320), (2564, 1120, 7777)), 4, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0153 : BasePool := (.leaf ⟨((-6815, -4060, -2320),
    (-4676,
    5945, 3332), (32, 4060, -7199)), 4, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0154 : BasePool := (.node gPool6p76_pool76Part0152
    gPool6p76_pool76Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0155 : BasePool := (.node gPool6p76_pool76Part0151
    gPool6p76_pool76Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0156 : BasePool := (.node gPool6p76_pool76Part0148
    gPool6p76_pool76Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0157 : BasePool := (.node gPool6p76_pool76Part0141
    gPool6p76_pool76Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0158 : BasePool := (.leaf ⟨((7199, -3332, 2320), (-4060,
    -5945, 4060), (32, -4676,
    -6815)), 4, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0159 : BasePool := (.leaf ⟨((6185, 5032, 2176), (-680,
    -2551, 7832), (5440, -6040, -1495)),
    4, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0160 : BasePool := (.node gPool6p76_pool76Part0158
    gPool6p76_pool76Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0161 : BasePool := (.leaf ⟨((-4535, 4640, 5120), (4640,
    6583, -1856), (-5120, 1856,
    -6217)), 4, 5, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0162 : BasePool := (.leaf ⟨((7175, 388, 4084), (4100,
    -959,
    -7112), (140, 8200, -1025)),
    4, 5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0163 : BasePool := (.node gPool6p76_pool76Part0161
    gPool6p76_pool76Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0164 : BasePool := (.node gPool6p76_pool76Part0160
    gPool6p76_pool76Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0165 : BasePool := (.leaf ⟨((-841, 7888, 2320), (2320,
    2465,
    -7540), (-7888, -116,
    -2465)), 4, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0166 : BasePool := (.leaf ⟨((-55, -3760, 7360), (-8240,
    -545, -340), (640, -7340, -3745)),
    2, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0167 : BasePool := (.node gPool6p76_pool76Part0165
    gPool6p76_pool76Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0168 : BasePool := (.leaf ⟨((-1677, -7470, 3114), (-6786,
    -435, -4698), (4410, -3510,
    -6045)), 0, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0169 : BasePool := (.leaf ⟨((-5335, -640, -6280), (6016,
    1975, -5312), (1912, -8000,
    -809)), 1, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0170 : BasePool := (.node gPool6p76_pool76Part0168
    gPool6p76_pool76Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0171 : BasePool := (.node gPool6p76_pool76Part0167
    gPool6p76_pool76Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0172 : BasePool := (.node gPool6p76_pool76Part0164
    gPool6p76_pool76Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0173 : BasePool := (.leaf ⟨((479, 3500, -7472), (-2572,
    7175,
    3196), (7840, 2140, 1505)), 2, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0174 : BasePool := (.leaf ⟨((-5545, -4840, 3760), (4456,
    -6665, -2008),
    (4208, 680, 7081)), 2, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0175 : BasePool := (.node gPool6p76_pool76Part0173
    gPool6p76_pool76Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0176 : BasePool := (.leaf ⟨((-3193, -7060, -2876), (7540,
    -2465,
    -2320), (1124, -3520, 7393)), 2, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0177 : BasePool := (.leaf ⟨((-7111, -3100, -2852), (2852,
    575,
    -7736), (3100, -7640, 575)), 2, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0178 : BasePool := (.node gPool6p76_pool76Part0176
    gPool6p76_pool76Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0179 : BasePool := (.node gPool6p76_pool76Part0175
    gPool6p76_pool76Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0180 : BasePool := (.leaf ⟨((-5215, -2272, -5996),
    (-4720, -3871, 5572), (-4340, 6940, 1145)), 2, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0181 : BasePool := (.leaf ⟨((4105, 6440, 3160), (3944,
    1015, -7192), (-5992, 5080, -2569)), 3, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0182 : BasePool := (.node gPool6p76_pool76Part0180
    gPool6p76_pool76Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0183 : BasePool := (.leaf ⟨((-4423, -6980, 164),
    (3940, -2335, 6880), (-5764, 3760, 4577)), 3, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0184 : BasePool := (.leaf ⟨((-6905, 1340, -4340),
    (-1988, 6209, 5080), (4084, 5288, -4865)), 3, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0185 : BasePool := (.node gPool6p76_pool76Part0183
    gPool6p76_pool76Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0186 : BasePool := (.node gPool6p76_pool76Part0182
    gPool6p76_pool76Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0187 : BasePool := (.node gPool6p76_pool76Part0179
    gPool6p76_pool76Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0188 : BasePool := (.node gPool6p76_pool76Part0172
    gPool6p76_pool76Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0189 : BasePool := (.node gPool6p76_pool76Part0157
    gPool6p76_pool76Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0190 : BasePool := (.leaf ⟨((385, 5240, -6380), (-3080,
    6017, 4756), (7660, 2156, 2233)), 3, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0191 : BasePool := (.leaf ⟨((505, -7732, -2876), (-8140,
    1,
    -1432), (1340, 2920, -7615)), 3, 5, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0192 : BasePool := (.node gPool6p76_pool76Part0190
    gPool6p76_pool76Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0193 : BasePool := (.leaf ⟨((-841, 2320, 7888), (7312,
    -3415, 1784), (3760, 7160, -1705)), 4, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0194 : BasePool := (.leaf ⟨((-4991, 1388, 6440), (-6100,
    -4025, -3860), (2488, -7084, 3455)), 4, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0195 : BasePool := (.node gPool6p76_pool76Part0193
    gPool6p76_pool76Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0196 : BasePool := (.node gPool6p76_pool76Part0192
    gPool6p76_pool76Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0197 : BasePool := (.leaf ⟨((-6815, -580, 4640), (-1828,
    7879, -1700), (-4304, -2428, -6625)), 4, 4, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0198 : BasePool := (.leaf ⟨((3415, 6224, 4232), (-3760,
    -2615, 6880), (6520, -4768, 1751)), 4, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0199 : BasePool := (.node gPool6p76_pool76Part0197
    gPool6p76_pool76Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0200 : BasePool := (.leaf ⟨((575, 5860, 5800), (-7076,
    3335,
    -2668), (-4232, -4780, 5249)), 4, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0201 : BasePool := (.leaf ⟨((-1607, 7580, 2876), (-6980,
    -2785, 3440), (4124, -1760, 6943)), 4, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0202 : BasePool := (.node gPool6p76_pool76Part0200
    gPool6p76_pool76Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0203 : BasePool := (.node gPool6p76_pool76Part0199
    gPool6p76_pool76Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0204 : BasePool := (.node gPool6p76_pool76Part0196
    gPool6p76_pool76Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0205 : BasePool := (.leaf ⟨((4897, -6496, 1460), (1904,
    3103, 7420), (-6380, -4060, 3335)),
    4, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0206 : BasePool := (.leaf ⟨((263, 7580, -3284), (1700,
    -3265, -7400), (-8084, -440, -1663)), 2, 3,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0207 : BasePool := (.node gPool6p76_pool76Part0205
    gPool6p76_pool76Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0208 : BasePool := (.leaf ⟨((2975, 2300, -7360), (2300,
    7265, 3200), (7360, -3200, 1975)), 1, 0,
    13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0209 : BasePool := (.leaf ⟨((3335, -5684, 4988), (-7340,
    -3745, 640), (1820, -4688, -6559)), 3, 5, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0210 : BasePool := (.node gPool6p76_pool76Part0208
    gPool6p76_pool76Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0211 : BasePool := (.node gPool6p76_pool76Part0207
    gPool6p76_pool76Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0212 : BasePool := (.leaf ⟨((-5715, -5706, 1758), (-2730,
    333, -7794), (5310, -5970,
    -2115)), 0, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0213 : BasePool := (.leaf ⟨((4221, 6990, 1278), (5310,
    -2115, -5970), (-4722, 3870,
    -5571)), 0, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0214 : BasePool := (.node gPool6p76_pool76Part0212
    gPool6p76_pool76Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0215 : BasePool := (.leaf ⟨((3123, 186, 7650), (2250,
    7875,
    -1110), (-7314, 2502,
    2925)), 0, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0216 : BasePool := (.leaf ⟨((449, -1180, 8168), (-932,
    -8135, -1124), (8200, -860, -575)),
    1, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0217 : BasePool := (.node gPool6p76_pool76Part0215
    gPool6p76_pool76Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0218 : BasePool := (.node gPool6p76_pool76Part0214
    gPool6p76_pool76Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0219 : BasePool := (.node gPool6p76_pool76Part0211
    gPool6p76_pool76Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0220 : BasePool := (.node gPool6p76_pool76Part0204
    gPool6p76_pool76Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0221 : BasePool := (.leaf ⟨((2815, -4904, 6028), (-7640,
    -575,
    3100), (-1420, -6628, -4729)), 1, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0222 : BasePool := (.leaf ⟨((6727, -4540, 1564), (4060,
    6815,
    2320), (-2564, -1120, 7777)), 3, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0223 : BasePool := (.node gPool6p76_pool76Part0221
    gPool6p76_pool76Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0224 : BasePool := (.leaf ⟨((8033, 580, 1856), (1700,
    1735,
    -7900), (-944, 8060, 1567)), 3, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0225 : BasePool := (.leaf ⟨((-5161, 448, 6440), (4480,
    6185,
    3160),
    (-4648, 5464, -4105)), 3, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0226 : BasePool := (.node gPool6p76_pool76Part0224
    gPool6p76_pool76Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0227 : BasePool := (.node gPool6p76_pool76Part0223
    gPool6p76_pool76Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0228 : BasePool := (.leaf ⟨((-7225, -3140, 2500), (-1436,
    -2785, -7648), (3748, -7120, 1889)), 4, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0229 : BasePool := (.leaf ⟨((1663, 440, 8084), (7400,
    3265,
    -1700), (-3284, 7580, 263)), 4, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0230 : BasePool := (.node gPool6p76_pool76Part0228
    gPool6p76_pool76Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0231 : BasePool := (.leaf ⟨((-1985, 5480, -5860), (5048,
    -3839,
    -5300), (-6236, -4852, -2425)), 4, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0232 : BasePool := (.leaf ⟨((3625, 1856, -7192), (640,
    7895,
    2360), (7400, -1592, 3319)), 4, 5, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0233 : BasePool := (.node gPool6p76_pool76Part0231
    gPool6p76_pool76Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0234 : BasePool := (.node gPool6p76_pool76Part0230
    gPool6p76_pool76Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0235 : BasePool := (.node gPool6p76_pool76Part0227
    gPool6p76_pool76Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0236 : BasePool := (.leaf ⟨((7415, 3416,
    1288), (1960, -6185, 5120), (3080, -4288, -6359)), 2, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0237 : BasePool := (.leaf ⟨((8225, -812, -16),
    (500, 5191, -6412), (640, 6380, 5215)), 3, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0238 : BasePool := (.node gPool6p76_pool76Part0236
    gPool6p76_pool76Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0239 : BasePool := (.leaf ⟨((-1505, -7840, -2140),
    (976, -2335, 7868), (-8068, 1180, 1351)), 4, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0240 : BasePool := (.leaf ⟨((1991, 6412, 4820), (-6580,
    -1535, 4760), (4588, -4984, 4735)), 3, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0241 : BasePool := (.node gPool6p76_pool76Part0239
    gPool6p76_pool76Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0242 : BasePool := (.node gPool6p76_pool76Part0238
    gPool6p76_pool76Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0243 : BasePool := (.leaf ⟨((2233, 6380,
    4756), (4060, 3335, -6380), (-6844, 4060, -2233)), 3, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0244 : BasePool := (.leaf ⟨((-3415, 1784,
    -7312), (-7160, 1705, 3760), (2320, 7888, 841)), 1, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0245 : BasePool := (.node gPool6p76_pool76Part0243
    gPool6p76_pool76Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0246 : BasePool := (.leaf ⟨((-5335, 1912,
    6016), (-6280, -809, -5312), (-640, -8000, 1975)), 4, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0247 : BasePool := (.leaf ⟨((-2785, 2332,
    -7424), (-580, 7801, 2668), (7760, 1420, -2465)), 4, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0248 : BasePool := (.node gPool6p76_pool76Part0246
    gPool6p76_pool76Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0249 : BasePool := (.node gPool6p76_pool76Part0245
    gPool6p76_pool76Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0250 : BasePool := (.node gPool6p76_pool76Part0242
    gPool6p76_pool76Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0251 : BasePool := (.node gPool6p76_pool76Part0235
    gPool6p76_pool76Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0252 : BasePool := (.node gPool6p76_pool76Part0220
    gPool6p76_pool76Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0253 : BasePool := (.node gPool6p76_pool76Part0189
    gPool6p76_pool76Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0254 : BasePool := (.node gPool6p76_pool76Part0126
    gPool6p76_pool76Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0255 : BasePool := (.leaf ⟨((3213, -1650, -7434), (1134,
    -7875, 2238), (-7530, -1890,
    -2835)), 0, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0256 : BasePool := (.leaf ⟨((-3905, -7160, 1340), (5240,
    -1705, 6160), (-5060, 3760,
    5345)), 2, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0257 : BasePool := (.node gPool6p76_pool76Part0255
    gPool6p76_pool76Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0258 : BasePool := (.leaf ⟨((-1607, -6980, -4124),
    (-7580,
    2785, -1760), (2876,
    3440, -6943)), 1, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0259 : BasePool := (.leaf ⟨((-641, -812, 8200), (-5740,
    5945, 140), (-5912, -5684,
    -1025)), 1, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0260 : BasePool := (.node gPool6p76_pool76Part0258
    gPool6p76_pool76Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0261 : BasePool := (.node gPool6p76_pool76Part0257
    gPool6p76_pool76Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0262 : BasePool := (.leaf ⟨((1271, 8072, -1240), (7160,
    -1705, -3760),
    (-3928, -496, -7255)), 1, 4, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0263 : BasePool := (.leaf ⟨((2135, 368, 7976), (4720,
    6601,
    -1568), (-6440,
    4960, 1495)), 1, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0264 : BasePool := (.node gPool6p76_pool76Part0262
    gPool6p76_pool76Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0265 : BasePool := (.leaf ⟨((-6209, -1340, 5288), (-1988,
    -6905, -4084),
    (5080, -4340, 4865)), 2, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0266 : BasePool := (.leaf ⟨((-8063, -20, -1816), (340,
    -8135, -1420),
    (-1784, -1460, 7937)), 2, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0267 : BasePool := (.node gPool6p76_pool76Part0265
    gPool6p76_pool76Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0268 : BasePool := (.node gPool6p76_pool76Part0264
    gPool6p76_pool76Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0269 : BasePool := (.node gPool6p76_pool76Part0261
    gPool6p76_pool76Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0270 : BasePool := (.leaf ⟨((-3415, -2440, 7120),
    (-6920, -2057, -4024), (2960, -7624, -1193)), 2, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0271 : BasePool := (.leaf ⟨((3265, -7580, 440),
    (-1700, -263, 8084), (-7400, -3284, -1663)), 2, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0272 : BasePool := (.node gPool6p76_pool76Part0270
    gPool6p76_pool76Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0273 : BasePool := (.leaf ⟨((-6185, -3944,
    -3808), (-4760, 1015, 6680), (-2720, 7192, -3031)), 2, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0274 : BasePool := (.leaf ⟨((-7265, -1180,
    3760), (2300, -7673, 2036), (3200, 2836, 7073)), 3, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0275 : BasePool := (.node gPool6p76_pool76Part0273
    gPool6p76_pool76Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0276 : BasePool := (.node gPool6p76_pool76Part0272
    gPool6p76_pool76Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0277 : BasePool := (.leaf ⟨((-2815, -7160, -3020), (-776,
    3455, -7468), (7732, -2260, -1849)), 4, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0278 : BasePool := (.leaf ⟨((3265, 3080, -6940), (-6328,
    -3071, -4340), (-4196, 7028, 1145)), 4, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0279 : BasePool := (.node gPool6p76_pool76Part0277
    gPool6p76_pool76Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0280 : BasePool := (.leaf ⟨((-8135, 428, -1396), (-1420,
    -479, 8128), (340, 8240, 545)), 4, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0281 : BasePool := (.leaf ⟨((505, 2876, 7732), (-1340,
    -7615, 2920), (8140, -1432, 1)), 3, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0282 : BasePool := (.node gPool6p76_pool76Part0280
    gPool6p76_pool76Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0283 : BasePool := (.node gPool6p76_pool76Part0279
    gPool6p76_pool76Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0284 : BasePool := (.node gPool6p76_pool76Part0276
    gPool6p76_pool76Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0285 : BasePool := (.node gPool6p76_pool76Part0269
    gPool6p76_pool76Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0286 : BasePool := (.leaf ⟨((-6535, 4780, 1660), (4852,
    6689, -160), (-1436, 848, -8095)), 4, 4,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0287 : BasePool := (.leaf ⟨((6665, 4280, 2360), (-2360,
    6313, -4784), (-4280, 3184, 6313)), 1, 6, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0288 : BasePool := (.node gPool6p76_pool76Part0286
    gPool6p76_pool76Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0289 : BasePool := (.leaf ⟨((2569, -7192, -3160), (-5080,
    1015, -6440), (5992, 3944, -4105)), 4, 4,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0290 : BasePool := (.leaf ⟨((-7687, 2684, 1420), (-316,
    3137, -7640), (-3020, -7160, -2815)), 2, 1, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0291 : BasePool := (.node gPool6p76_pool76Part0289
    gPool6p76_pool76Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0292 : BasePool := (.node gPool6p76_pool76Part0288
    gPool6p76_pool76Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0293 : BasePool := (.leaf ⟨((-5879, -328, 5800), (-4280,
    -5335, -4640), (3928, -6304,
    3625)), 3, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0294 : BasePool := (.leaf ⟨((545, 340, -8240), (7412,
    -3641,
    340), (-3616, -7412, -545)),
    4, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0295 : BasePool := (.node gPool6p76_pool76Part0293
    gPool6p76_pool76Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0296 : BasePool := (.leaf ⟨((-4295, 6668, 2324), (7060,
    4001, 1568), (140, 2800, -7775)),
    4, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0297 : BasePool := (.leaf ⟨((8095, 1436, 848), (1660,
    -6535,
    -4780), (-160, 4852, -6689)), 4, 5,
    19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0298 : BasePool := (.node gPool6p76_pool76Part0296
    gPool6p76_pool76Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0299 : BasePool := (.node gPool6p76_pool76Part0295
    gPool6p76_pool76Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0300 : BasePool := (.node gPool6p76_pool76Part0292
    gPool6p76_pool76Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0301 : BasePool := (.leaf ⟨((3233, 6100, -4544), (-5300,
    -1735, -6100), (-5456,
    5300, 3233)), 4, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0302 : BasePool := (.leaf ⟨((-4823, -800, 6664), (2720,
    -7735, 1040), (6136, 2800,
    4777)), 1, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0303 : BasePool := (.node gPool6p76_pool76Part0301
    gPool6p76_pool76Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0304 : BasePool := (.leaf ⟨((8135, -580, -1340), (-860,
    -8033, -1744), (-1180,
    1856, -7967)), 2, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0305 : BasePool := (.leaf ⟨((7361, -1700, 3352), (-3548,
    -5575, 4964), (1240, -5860,
    -5695)), 4, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0306 : BasePool := (.node gPool6p76_pool76Part0304
    gPool6p76_pool76Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0307 : BasePool := (.node gPool6p76_pool76Part0303
    gPool6p76_pool76Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0308 : BasePool := (.leaf ⟨((-2233, 6844, -4060), (-4756,
    2233, 6380),
    (6380, 4060, 3335)), 3, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0309 : BasePool := (.leaf ⟨((3265, -3080, 6940), (6328,
    -3071, -4340), (4196,
    7028, 1145)), 1, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0310 : BasePool := (.node gPool6p76_pool76Part0308
    gPool6p76_pool76Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0311 : BasePool := (.leaf ⟨((-8263, 140, 116), (-140,
    -1535,
    -8120), (-116,
    -8120, 1537)), 1, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0312 : BasePool := (.leaf ⟨((65, -1540, 8120), (2044,
    -7865,
    -1508), (8008, 2020,
    319)), 1, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0313 : BasePool := (.node gPool6p76_pool76Part0311
    gPool6p76_pool76Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0314 : BasePool := (.node gPool6p76_pool76Part0310
    gPool6p76_pool76Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0315 : BasePool := (.node gPool6p76_pool76Part0307
    gPool6p76_pool76Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0316 : BasePool := (.node gPool6p76_pool76Part0300
    gPool6p76_pool76Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0317 : BasePool := (.node gPool6p76_pool76Part0285
    gPool6p76_pool76Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0318 : BasePool := (.leaf ⟨((-1663, 8084, 440),
    (-3284, -263, -7580), (-7400, -1700, 3265)), 1, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0319 : BasePool := (.leaf ⟨((5129, 728, 6440), (-6440,
    1495, 4960), (-728, -8096, 1495)), 1, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0320 : BasePool := (.node gPool6p76_pool76Part0318
    gPool6p76_pool76Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0321 : BasePool := (.leaf ⟨((8033, -1744, 860), (-1856,
    -7967, 1180), (580, -1340, -8135)), 1, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0322 : BasePool := (.leaf ⟨((3905, -4924, -5368), (-5060,
    -6215, 2020), (-5240, 2332, -5951)), 1, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0323 : BasePool := (.node gPool6p76_pool76Part0321
    gPool6p76_pool76Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0324 : BasePool := (.node gPool6p76_pool76Part0320
    gPool6p76_pool76Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0325 : BasePool := (.leaf ⟨((4865, 1736,
    6452), (-5960, 4735, 3220), (-3020, -6548, 4039)), 1, 6, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0326 : BasePool := (.leaf ⟨((-4897, 1904,
    -6380), (-6496, -3103, 4060), (-1460, 7420, 3335)), 2, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0327 : BasePool := (.node gPool6p76_pool76Part0325
    gPool6p76_pool76Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0328 : BasePool := (.leaf ⟨((4537,
    -6884, -580), (-5884, -3487, -4640), (3620, 2960, -6815)), 2, 1, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0329 : BasePool := (.leaf ⟨((-4735,
    4820, -4760), (-4588, 1991, 6580), (4984, 6412, 1535)), 2, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0330 : BasePool := (.node gPool6p76_pool76Part0328
    gPool6p76_pool76Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0331 : BasePool := (.node gPool6p76_pool76Part0327
    gPool6p76_pool76Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0332 : BasePool := (.node gPool6p76_pool76Part0324
    gPool6p76_pool76Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0333 : BasePool := (.leaf ⟨((-7711, -2848, -860), (400,
    1375, -8140), (2948, -7636, -1145)), 2, 1, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0334 : BasePool := (.leaf ⟨((6817, -4640, -556), (1040,
    2465, -7820), (4556, 6380, 2617)), 2, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0335 : BasePool := (.node gPool6p76_pool76Part0333
    gPool6p76_pool76Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0336 : BasePool := (.leaf ⟨((7801, 2260, 1532), (-2668,
    7295, 2824), (-580, -3160, 7615)), 2, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0337 : BasePool := (.leaf ⟨((6569, 2408, -4400), (280,
    -7415, -3640), (-5008, 2744, -5975)), 2, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0338 : BasePool := (.node gPool6p76_pool76Part0336
    gPool6p76_pool76Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0339 : BasePool := (.node gPool6p76_pool76Part0335
    gPool6p76_pool76Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0340 : BasePool := (.leaf ⟨((-4735, -3220, -5960),
    (-6548,
    4039, 3020), (1736, 6452, -4865)), 2, 4, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0341 : BasePool := (.leaf ⟨((8183, -1144, -200), (-56,
    1033,
    -8200), (1160, 8120, 1015)), 2, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0342 : BasePool := (.node gPool6p76_pool76Part0340
    gPool6p76_pool76Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0343 : BasePool := (.leaf ⟨((-6185, -5216, 1688), (-4640,
    3625, -5800), (2920, -5288, -5641)), 2, 6, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0344 : BasePool := (.leaf ⟨((5345, 4124, 4768), (-5060,
    6535, 20), (-3760, -2932, 6751)), 2, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0345 : BasePool := (.node gPool6p76_pool76Part0343
    gPool6p76_pool76Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0346 : BasePool := (.node gPool6p76_pool76Part0342
    gPool6p76_pool76Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0347 : BasePool := (.node gPool6p76_pool76Part0339
    gPool6p76_pool76Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0348 : BasePool := (.node gPool6p76_pool76Part0332
    gPool6p76_pool76Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0349 : BasePool := (.leaf ⟨((-4345, 6692, -2156), (-4060,
    -319, 7192), (5740, 4840,
    3455)), 2, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0350 : BasePool := (.leaf ⟨((1495, -7976, 1568), (6440,
    2135, 4720), (-4960, 368, 6601)),
    2, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0351 : BasePool := (.node gPool6p76_pool76Part0349
    gPool6p76_pool76Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0352 : BasePool := (.leaf ⟨((-6017, -4756, -3080), (2156,
    2233, -7660), (5240, -6380,
    -385)), 3, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0353 : BasePool := (.leaf ⟨((7673, 2764, 1340), (-2164,
    7423, -2920), (-2180, 2360, 7615)),
    3, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0354 : BasePool := (.node gPool6p76_pool76Part0352
    gPool6p76_pool76Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0355 : BasePool := (.node gPool6p76_pool76Part0351
    gPool6p76_pool76Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0356 : BasePool := (.leaf ⟨((7417, 140, -3644), (3020,
    -4865, 5960), (-2044,
    -6680, -4417)), 3, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0357 : BasePool := (.leaf ⟨((-647, -6220, 5404), (-4340,
    4865, 5080), (-7004,
    -2440, -3647)), 3, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0358 : BasePool := (.node gPool6p76_pool76Part0356
    gPool6p76_pool76Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0359 : BasePool := (.leaf ⟨((6049, -2320, -5132), (-5632,
    -2465, -5524),
    (20, 7540, -3385)), 3, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0360 : BasePool := (.leaf ⟨((1351, -8068, 1180), (2140,
    1505, 7840), (-7868,
    -976, 2335)), 3, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0361 : BasePool := (.node gPool6p76_pool76Part0359
    gPool6p76_pool76Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0362 : BasePool := (.node gPool6p76_pool76Part0358
    gPool6p76_pool76Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0363 : BasePool := (.node gPool6p76_pool76Part0355
    gPool6p76_pool76Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0364 : BasePool := (.leaf ⟨((959, -7112, 4100), (-8200,
    -1025,
    140), (388, -4084, -7175)), 3, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0365 : BasePool := (.leaf ⟨((4735, -6700, 1000), (6740,
    4537, -1516),
    (680, 1684, 8063)), 3, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0366 : BasePool := (.node gPool6p76_pool76Part0364
    gPool6p76_pool76Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0367 : BasePool := (.leaf ⟨((2785, 1616, 7612), (-160,
    8095,
    -1660),
    (-7780, 412, 2759)), 3, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0368 : BasePool := (.leaf ⟨((6215, 2836, 4652), (2540,
    4735,
    -6280), (-4820,
    6152, 2689)), 3, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0369 : BasePool := (.node gPool6p76_pool76Part0367
    gPool6p76_pool76Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0370 : BasePool := (.node gPool6p76_pool76Part0366
    gPool6p76_pool76Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0371 : BasePool := (.leaf ⟨((-3905, 7160, 1340), (7192,
    4031, -580),
    (-1156, 892, -8135)), 4, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0372 : BasePool := (.leaf ⟨((-6185, -4480, -3160), (448,
    -5161, 6440),
    (-5464, 4648, 4105)), 4, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0373 : BasePool := (.node gPool6p76_pool76Part0371
    gPool6p76_pool76Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0374 : BasePool := (.leaf ⟨((-5641, 5800, -1688), (5288,
    3625,
    -5216), (-2920, -4640, -6185)), 4, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0375 : BasePool := (.leaf ⟨((-7127, -3520, 2264), (640,
    -5335,
    -6280), (4136, -5240, 4873)), 4, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0376 : BasePool := (.node gPool6p76_pool76Part0374
    gPool6p76_pool76Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0377 : BasePool := (.node gPool6p76_pool76Part0373
    gPool6p76_pool76Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0378 : BasePool := (.node gPool6p76_pool76Part0370
    gPool6p76_pool76Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0379 : BasePool := (.node gPool6p76_pool76Part0363
    gPool6p76_pool76Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0380 : BasePool := (.node gPool6p76_pool76Part0348
    gPool6p76_pool76Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0381 : BasePool := (.node gPool6p76_pool76Part0317
    gPool6p76_pool76Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0382 : BasePool := (.leaf ⟨((457, -7840, 2576), (-1120,
    -2615, -7760), (8176, 80, -1207)), 4, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0383 : BasePool := (.leaf ⟨((-7465, -1760, -3080), (2464,
    -7735, -1552), (-2552, -2320, 7511)), 4, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0384 : BasePool := (.node gPool6p76_pool76Part0382
    gPool6p76_pool76Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0385 : BasePool := (.leaf ⟨((-6905, -4540, 140), (1796,
    -2495, 7672), (-4172, 6440, 3071)), 4, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0386 : BasePool := (.leaf ⟨((-5897, -3640, -4504), (3080,
    -7415, 1960), (-4904, -280, 6647)), 4, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0387 : BasePool := (.node gPool6p76_pool76Part0385
    gPool6p76_pool76Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0388 : BasePool := (.node gPool6p76_pool76Part0384
    gPool6p76_pool76Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0389 : BasePool := (.leaf ⟨((-4729, 5572, -3860), (-5180,
    65, 6440), (4372, 6104, 3455)), 4, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0390 : BasePool := (.leaf ⟨((-2345, 6968, 3776), (-3640,
    2551, -6968), (-7040, -3640, 2345)), 4, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0391 : BasePool := (.node gPool6p76_pool76Part0389
    gPool6p76_pool76Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0392 : BasePool := (.leaf ⟨((7105, 3944, 1508), (-3640,
    4225, 6100), (2140, -5908, 5369)), 4, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0393 : BasePool := (.leaf ⟨((-7105, -3812, 1816), (-4060,
    5191, -4988), (1160, -5180, -6335)), 4, 6, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0394 : BasePool := (.node gPool6p76_pool76Part0392
    gPool6p76_pool76Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0395 : BasePool := (.node gPool6p76_pool76Part0391
    gPool6p76_pool76Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0396 : BasePool := (.node gPool6p76_pool76Part0388
    gPool6p76_pool76Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0397 : BasePool := (.leaf ⟨((-55, 3760, -7360), (8240,
    -545,
    -340), (-640, -7340, -3745)),
    3, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0398 : BasePool := (.leaf ⟨((5249, 6380, -232), (2068,
    -1415, 7876), (6040, -5060, -2495)), 1, 3,
    9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0399 : BasePool := (.node gPool6p76_pool76Part0397
    gPool6p76_pool76Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0400 : BasePool := (.leaf ⟨((5729, -5860, -1072), (2428,
    3655, -7004), (5440, 4540, 4255)), 1, 3,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0401 : BasePool := (.leaf ⟨((-7777, 2020, -1936), (-1540,
    -7865, -2020), (-2336, -1540, 7777)), 3, 2, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0402 : BasePool := (.node gPool6p76_pool76Part0400
    gPool6p76_pool76Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0403 : BasePool := (.node gPool6p76_pool76Part0399
    gPool6p76_pool76Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0404 : BasePool := (.leaf ⟨((6521, 2428, 4460), (5060,
    -2495, -6040), (-428, 7496, -3455)),
    3, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0405 : BasePool := (.leaf ⟨((6435, -2730, -4410), (1386,
    7677, -2730), (4998, 1386, 6435)), 0, 4,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0406 : BasePool := (.node gPool6p76_pool76Part0404
    gPool6p76_pool76Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0407 : BasePool := (.leaf ⟨((2297, -4196, 6740), (-7804,
    97,
    2720), (-1460, -7120, -3935)), 3, 4,
    14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0408 : BasePool := (.leaf ⟨((-3625, -4640, 5800), (7424,
    -2465, 2668), (232, 6380, 5249)), 4, 3, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0409 : BasePool := (.node gPool6p76_pool76Part0407
    gPool6p76_pool76Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0410 : BasePool := (.node gPool6p76_pool76Part0406
    gPool6p76_pool76Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0411 : BasePool := (.node gPool6p76_pool76Part0403
    gPool6p76_pool76Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0412 : BasePool := (.node gPool6p76_pool76Part0396
    gPool6p76_pool76Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0413 : BasePool := (.leaf ⟨((-5795, -190, -5890), (1634,
    7885, -1862), (5662,
    -2470, -5491)), 4, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0414 : BasePool := (.leaf ⟨((2015, -6700, 4400), (-6100,
    -4225, -3640), (5200,
    -2360, -5975)), 1, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0415 : BasePool := (.node gPool6p76_pool76Part0413
    gPool6p76_pool76Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0416 : BasePool := (.leaf ⟨((1991, -6580, -4588), (-6412,
    1535, -4984),
    (4820, 4760, -4735)), 1, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0417 : BasePool := (.leaf ⟨((-5825, 3676, -4568), (-860,
    -6905, -4460),
    (-5800, -2668, 5249)), 1, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0418 : BasePool := (.node gPool6p76_pool76Part0416
    gPool6p76_pool76Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0419 : BasePool := (.node gPool6p76_pool76Part0415
    gPool6p76_pool76Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0420 : BasePool := (.leaf ⟨((833, 4540, -6856), (-7420,
    3385, 1340), (3544, 6020, 4417)), 3, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0421 : BasePool := (.leaf ⟨((-3071, 4340, 6328), (-7028,
    1145,
    -4196), (-3080, -6940, 3265)), 3, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0422 : BasePool := (.node gPool6p76_pool76Part0420
    gPool6p76_pool76Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0423 : BasePool := (.leaf ⟨((-575, -5800, 5860), (5608,
    4031, 4540), (-6044, 4292, 3655)), 3, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0424 : BasePool := (.leaf ⟨((1735, 7340, -3380), (580,
    3335,
    7540), (8060, -1820, 185)), 3, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0425 : BasePool := (.node gPool6p76_pool76Part0423
    gPool6p76_pool76Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0426 : BasePool := (.node gPool6p76_pool76Part0422
    gPool6p76_pool76Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0427 : BasePool := (.node gPool6p76_pool76Part0419
    gPool6p76_pool76Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0428 : BasePool := (.leaf ⟨((-3027, 5886,
    4950), (-270, 5235, -6390), (-7686, -2502, -1725)), 0, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0429 : BasePool := (.leaf ⟨((4537, -580,
    -6884), (-3620, 6815, -2960), (5884, 4640, 3487)), 3, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0430 : BasePool := (.node gPool6p76_pool76Part0428
    gPool6p76_pool76Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0431 : BasePool := (.leaf ⟨((6185,
    -4760, 2720), (3944, 1015, -7192), (3808, 6680, 3031)), 3, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0432 : BasePool := (.leaf ⟨((6815, 4480,
    -1340), (-4640, 6185, -2920), (-580, 3160, 7615)), 4, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0433 : BasePool := (.node gPool6p76_pool76Part0431
    gPool6p76_pool76Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0434 : BasePool := (.node gPool6p76_pool76Part0430
    gPool6p76_pool76Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0435 : BasePool := (.leaf ⟨((-545, -8240, 340), (-3616,
    545,
    7412), (-7412, 340, -3641)), 1, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0436 : BasePool := (.leaf ⟨((-7225,
    3140, -2500), (1436, -2785, -7648), (-3748, -7120, 1889)), 1, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0437 : BasePool := (.node gPool6p76_pool76Part0435
    gPool6p76_pool76Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0438 : BasePool := (.leaf ⟨((5945, -140, 5740), (-5684,
    1025, 5912), (-812, -8200, 641)), 4, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0439 : BasePool := (.leaf ⟨((127,
    20, 8264), (-2540, 7865, 20), (-7864, -2540, 127)), 4, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0440 : BasePool := (.node gPool6p76_pool76Part0438
    gPool6p76_pool76Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0441 : BasePool := (.node gPool6p76_pool76Part0437
    gPool6p76_pool76Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0442 : BasePool := (.node gPool6p76_pool76Part0434
    gPool6p76_pool76Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0443 : BasePool := (.node gPool6p76_pool76Part0427
    gPool6p76_pool76Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0444 : BasePool := (.node gPool6p76_pool76Part0412
    gPool6p76_pool76Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0445 : BasePool := (.leaf ⟨((-4365, 3006, 6342), (5970,
    5517, 1494), (-3690, 5370, -5085)), 0, 6,
    11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0446 : BasePool := (.leaf ⟨((5897, 3080, 4904), (3640,
    -7415, 280), (4504, 1960, -6647)), 1, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0447 : BasePool := (.node gPool6p76_pool76Part0445
    gPool6p76_pool76Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0448 : BasePool := (.leaf ⟨((1985, -3620, 7160), (7972,
    1721, -1340), (-904, 7228, 3905)), 3, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0449 : BasePool := (.leaf ⟨((-3935, 2720, 6740), (-7120,
    97,
    -4196), (-1460, -7804, 2297)), 4, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0450 : BasePool := (.node gPool6p76_pool76Part0448
    gPool6p76_pool76Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0451 : BasePool := (.node gPool6p76_pool76Part0447
    gPool6p76_pool76Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0452 : BasePool := (.leaf ⟨((4417, 6680, -2044), (-5960,
    4865, 3020), (3644, -140, 7417)), 4, 2,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0453 : BasePool := (.leaf ⟨((3385, 1340, -7420), (-6044,
    5345, -1792), (4508, 6160, 3169)), 4, 2, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0454 : BasePool := (.node gPool6p76_pool76Part0452
    gPool6p76_pool76Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0455 : BasePool := (.leaf ⟨((-6049, 5632, -20), (-2320,
    -2465, 7540), (5132, 5524, 3385)), 4, 4, 20,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0456 : BasePool := (.leaf ⟨((-1985, -7780, 1960), (-868,
    -1799, -8020), (7976, -2132, -385)), 3, 1, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0457 : BasePool := (.node gPool6p76_pool76Part0455
    gPool6p76_pool76Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0458 : BasePool := (.node gPool6p76_pool76Part0454
    gPool6p76_pool76Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0459 : BasePool := (.node gPool6p76_pool76Part0451
    gPool6p76_pool76Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0460 : BasePool := (.leaf ⟨((-5033, -6256, -1960), (5744,
    -3017, -5120), (3160,
    -4480, 6185)), 4, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0461 : BasePool := (.leaf ⟨((-5545, 4840, -3760), (-4456,
    -6665, -2008), (-4208,
    680, 7081)), 3, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0462 : BasePool := (.node gPool6p76_pool76Part0460
    gPool6p76_pool76Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0463 : BasePool := (.leaf ⟨((4295, 3940, -5860), (-5564,
    -2335, -5648),
    (-4348, 6880, 1439)), 3, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0464 : BasePool := (.leaf ⟨((-7511, -2320, -2552), (1552,
    -7735, 2464),
    (-3080, 1760, 7465)), 3, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0465 : BasePool := (.node gPool6p76_pool76Part0463
    gPool6p76_pool76Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0466 : BasePool := (.node gPool6p76_pool76Part0462
    gPool6p76_pool76Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0467 : BasePool := (.leaf ⟨((-3871, -7280, -572), (3328,
    -2335, 7196), (-6500, 3140, 4025)), 4, 3, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0468 : BasePool := (.leaf ⟨((-5795, 190, 5890), (-1634,
    7885,
    -1862), (-5662, -2470, -5491)), 1, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0469 : BasePool := (.node gPool6p76_pool76Part0467
    gPool6p76_pool76Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0470 : BasePool := (.leaf ⟨((3415, 2320, -7160), (2960,
    6815, 3620), (6920, -4060, 1985)), 1, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0471 : BasePool := (.leaf ⟨((7585, 2540, -2080), (3220,
    -4735,
    5960), (640, -6280, -5335)), 4, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0472 : BasePool := (.node gPool6p76_pool76Part0470
    gPool6p76_pool76Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0473 : BasePool := (.node gPool6p76_pool76Part0469
    gPool6p76_pool76Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0474 : BasePool := (.node gPool6p76_pool76Part0466
    gPool6p76_pool76Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0475 : BasePool := (.node gPool6p76_pool76Part0459
    gPool6p76_pool76Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0476 : BasePool := (.leaf ⟨((5715,
    -4722, -3654), (2610, 6525, -4350), (5370, 1854, 6003)), 0, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0477 : BasePool := (.leaf ⟨((5715, -5886,
    1002), (4830, 5373, 4014), (-3510, -2190, 7155)), 0, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0478 : BasePool := (.node gPool6p76_pool76Part0476
    gPool6p76_pool76Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0479 : BasePool := (.leaf ⟨((2835, -6510,
    -4230), (1890, -3789, 7098), (-7530, -3402, 189)), 0, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0480 : BasePool := (.leaf ⟨((7265, 1180, 3760),
    (-3940, 2335, 6880), (-80, -7840, 2615)), 4, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0481 : BasePool := (.node gPool6p76_pool76Part0479
    gPool6p76_pool76Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0482 : BasePool := (.node gPool6p76_pool76Part0478
    gPool6p76_pool76Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0483 : BasePool := (.leaf ⟨((-7101,
    4050, -1218), (2190, 1485, -7830), (-3618, -7050, -2349)), 0, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0484 : BasePool := (.leaf ⟨((-2873,
    7420, 2236), (5180, 65, 6440), (5764, 3640, -4673)), 1, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0485 : BasePool := (.node gPool6p76_pool76Part0483
    gPool6p76_pool76Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0486 : BasePool := (.leaf ⟨((7255,
    3760, 1240), (496, 1705, -8072), (-3928, 7160, 1271)), 1, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0487 : BasePool := (.leaf ⟨((2519, 3200,
    -7192), (-7808, 1975, -1856), (1000, 7360, 3625)), 1, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0488 : BasePool := (.node gPool6p76_pool76Part0486
    gPool6p76_pool76Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0489 : BasePool := (.node gPool6p76_pool76Part0485
    gPool6p76_pool76Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0490 : BasePool := (.node gPool6p76_pool76Part0482
    gPool6p76_pool76Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0491 : BasePool := (.leaf ⟨((6985, 3760, 2320), (-1616,
    -1865, 7888), (4112, -7120, -841)), 1, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0492 : BasePool := (.leaf ⟨((4663, 3280, -5984), (4400,
    -6985, -400), (-5216, -2960, -5687)), 1, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0493 : BasePool := (.node gPool6p76_pool76Part0491
    gPool6p76_pool76Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0494 : BasePool := (.leaf ⟨((7255, -3440, 1960), (-3248,
    -7511, -1160), (2264, 248, -7945)), 1, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0495 : BasePool := (.leaf ⟨((-7105, -4060, 1160), (-1628,
    4729, 6580), (-3896, 5428, -4865)), 1, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0496 : BasePool := (.node gPool6p76_pool76Part0494
    gPool6p76_pool76Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0497 : BasePool := (.node gPool6p76_pool76Part0493
    gPool6p76_pool76Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0498 : BasePool := (.leaf ⟨((-7801, -2332, -1420), (580,
    2785, -7760), (2668, -7424, -2465)), 1, 4, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0499 : BasePool := (.leaf ⟨((1985, -7192, -3556), (6920,
    -319, 4508), (-4060, -4060, 5945)), 1, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0500 : BasePool := (.node gPool6p76_pool76Part0498
    gPool6p76_pool76Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0501 : BasePool := (.leaf ⟨((6535, -4820, 1540), (3020,
    1697, -7504), (4060, 6496, 3103)), 1, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0502 : BasePool := (.leaf ⟨((-1505, 5668, 5824), (-8060,
    -1799, -332), (1040, -5740, 5855)), 1, 5, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0503 : BasePool := (.node gPool6p76_pool76Part0501
    gPool6p76_pool76Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0504 : BasePool := (.node gPool6p76_pool76Part0500
    gPool6p76_pool76Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0505 : BasePool := (.node gPool6p76_pool76Part0497
    gPool6p76_pool76Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0506 : BasePool := (.node gPool6p76_pool76Part0490
    gPool6p76_pool76Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0507 : BasePool := (.node gPool6p76_pool76Part0475
    gPool6p76_pool76Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0508 : BasePool := (.node gPool6p76_pool76Part0444
    gPool6p76_pool76Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0509 : BasePool := (.node gPool6p76_pool76Part0381
    gPool6p76_pool76Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76Part0510 : BasePool := (.node gPool6p76_pool76Part0254
    gPool6p76_pool76Part0509)

/-- Generated certificate root. -/
noncomputable def pool76 : BasePool := gPool6p76_pool76Part0510

theorem pool76_ok : poolValid 19 29 dirs19 dirs29 pool76 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
