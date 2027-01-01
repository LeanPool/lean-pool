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
noncomputable abbrev gPool6p76_pool76_part_0000 : BasePool := (.leaf ⟨((7673, -1340, -2764), (2180,
    7615, 2360), (2164, -2920, 7423)), 3, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0001 : BasePool := (.leaf ⟨((-4031, -5800, -4292),
    (-4808,
    5825,
    -3356), (5380, 860, -6215)), 3, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0002 : BasePool := (.node gPool6p76_pool76_part_0000
    gPool6p76_pool76_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0003 : BasePool := (.leaf ⟨((1375, -4564, -6752), (-6860,
    -4345, 1540), (-4400, 5348, -4511)), 3, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0004 : BasePool := (.leaf ⟨((8135, -1268, -724), (-20,
    4001,
    -7232), (1460, 7120, 3935)), 3, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0005 : BasePool := (.node gPool6p76_pool76_part_0003
    gPool6p76_pool76_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0006 : BasePool := (.node gPool6p76_pool76_part_0002
    gPool6p76_pool76_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0007 : BasePool := (.leaf ⟨((-1799, -1780, 7868),
    (6668, -4865, 424), (4540, 6440, 2495)), 4, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0008 : BasePool := (.leaf ⟨((7081, -3760, -2008), (4208,
    5545, 4456), (-680, -4840, 6665)), 4, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0009 : BasePool := (.node gPool6p76_pool76_part_0007
    gPool6p76_pool76_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0010 : BasePool := (.leaf ⟨((8191, 1100, -88), (1012,
    -7225, 3884), (440, -3860, -7295)), 4, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0011 : BasePool := (.leaf ⟨((8063, -20, 1816), (340,
    8135,
    -1420), (-1784, 1460, 7937)), 4, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0012 : BasePool := (.node gPool6p76_pool76_part_0010
    gPool6p76_pool76_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0013 : BasePool := (.node gPool6p76_pool76_part_0009
    gPool6p76_pool76_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0014 : BasePool := (.node gPool6p76_pool76_part_0006
    gPool6p76_pool76_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0015 : BasePool := (.leaf ⟨((-5825, -3676,
    4568), (860, -6905, -4460), (5800, -2668, 5249)), 4, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0016 : BasePool := (.leaf ⟨((-2783, 6160, -4756),
    (640, 5215, 6380), (7756, 1780, -2233)), 2, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0017 : BasePool := (.node gPool6p76_pool76_part_0015
    gPool6p76_pool76_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0018 : BasePool := (.leaf ⟨((3913, 3440, -6416),
    (-7280, 1865, -3440), (16, 7280, 3913)), 3, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0019 : BasePool := (.leaf ⟨((2695, 7108, 3244), (1540,
    2881, -7592), (-7660, 3080, -385)), 1, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0020 : BasePool := (.node gPool6p76_pool76_part_0018
    gPool6p76_pool76_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0021 : BasePool := (.node gPool6p76_pool76_part_0017
    gPool6p76_pool76_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0022 : BasePool := (.leaf ⟨((4985, 6556, 692),
    (-4540, 2785, 6320), (4780, -4192, 5281)), 3, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0023 : BasePool := (.leaf ⟨((545, 4672, -6796), (-3760,
    -5921, -4372), (-7340, 3380, 1735)), 3, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0024 : BasePool := (.node gPool6p76_pool76_part_0022
    gPool6p76_pool76_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0025 : BasePool := (.leaf ⟨((-265, 8200, 1000), (5960,
    -503, 5704), (5720, 904, -5897)), 4, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0026 : BasePool := (.leaf ⟨((-7895, 1336, -2048), (2360,
    5975,
    -5200), (640, -5552, -6089)), 1, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0027 : BasePool := (.node gPool6p76_pool76_part_0025
    gPool6p76_pool76_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0028 : BasePool := (.node gPool6p76_pool76_part_0024
    gPool6p76_pool76_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0029 : BasePool := (.node gPool6p76_pool76_part_0021
    gPool6p76_pool76_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0030 : BasePool := (.node gPool6p76_pool76_part_0014
    gPool6p76_pool76_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0031 : BasePool := (.leaf ⟨((7481,
    3500, -308), (-308, 1375, 8144), (3500, -7360, 1375)), 2, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0032 : BasePool := (.leaf ⟨((-4295, -5860,
    3940), (-4348, -1439, -6880), (5564, -5648, -2335)), 3, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0033 : BasePool := (.node gPool6p76_pool76_part_0031
    gPool6p76_pool76_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0034 : BasePool := (.leaf ⟨((2785,
    6980, -3440), (-3812, 4409, 5860), (6784, -388, 4705)), 3, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0035 : BasePool := (.leaf ⟨((2689, -3160,
    -7148), (3352, 7295, -1964), (7060, -2260, 3655)), 3, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0036 : BasePool := (.node gPool6p76_pool76_part_0034
    gPool6p76_pool76_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0037 : BasePool := (.node gPool6p76_pool76_part_0033
    gPool6p76_pool76_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0038 : BasePool := (.leaf ⟨((-6983, 4340, 844), (3860,
    5215,
    5120), (2156, 4720, -6433)), 3, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0039 : BasePool := (.leaf ⟨((7673,
    -2836, 1180), (-2036, -7073, -3760), (2300, 3200, -7265)), 2, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0040 : BasePool := (.node gPool6p76_pool76_part_0038
    gPool6p76_pool76_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0041 : BasePool := (.leaf ⟨((-65, 8260, -280), (7364,
    185,
    3748), (3752, -220, -7361)), 2, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0042 : BasePool := (.leaf ⟨((-1535,
    4984, -6412), (4760, -4735, -4820), (-6580, -4588, -1991)), 2, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0043 : BasePool := (.node gPool6p76_pool76_part_0041
    gPool6p76_pool76_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0044 : BasePool := (.node gPool6p76_pool76_part_0040
    gPool6p76_pool76_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0045 : BasePool := (.node gPool6p76_pool76_part_0037
    gPool6p76_pool76_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0046 : BasePool := (.leaf ⟨((-1535, -6412, 4984), (-6580,
    -1991, -4588), (4760, -4820, -4735)), 3, 5, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0047 : BasePool := (.leaf ⟨((6905, 1340, 4340), (-1988,
    -6209, 5080), (4084, -5288, -4865)), 1, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0048 : BasePool := (.node gPool6p76_pool76_part_0046
    gPool6p76_pool76_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0049 : BasePool := (.leaf ⟨((-4423, 6980, 164), (-3940,
    -2335, -6880), (-5764, -3760, 4577)), 1, 3, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0050 : BasePool := (.leaf ⟨((-3335, 4060, 6380), (-676,
    -7105, 4168), (7532, 1160, 3199)), 2, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0051 : BasePool := (.node gPool6p76_pool76_part_0049
    gPool6p76_pool76_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0052 : BasePool := (.node gPool6p76_pool76_part_0048
    gPool6p76_pool76_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0053 : BasePool := (.leaf ⟨((-5695, 5660, 1960), (2524,
    -185, 7868), (5432, 6020, -1601)), 2, 3,
    19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0054 : BasePool := (.leaf ⟨((7775, -140, -2800), (-2324,
    4295, -6668), (1568, 7060, 4001)), 3, 3, 9,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0055 : BasePool := (.node gPool6p76_pool76_part_0053
    gPool6p76_pool76_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0056 : BasePool := (.leaf ⟨((-1849, -5660, -5732), (6268,
    -4705, 2624), (-5060, -3760, 5345)), 4, 2,
    6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0057 : BasePool := (.leaf ⟨((2465, 7540, 2320), (5524,
    -3385, 5132), (5632, 20, -6049)), 4, 2, 16,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0058 : BasePool := (.node gPool6p76_pool76_part_0056
    gPool6p76_pool76_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0059 : BasePool := (.node gPool6p76_pool76_part_0055
    gPool6p76_pool76_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0060 : BasePool := (.node gPool6p76_pool76_part_0052
    gPool6p76_pool76_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0061 : BasePool := (.node gPool6p76_pool76_part_0045
    gPool6p76_pool76_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0062 : BasePool := (.node gPool6p76_pool76_part_0030
    gPool6p76_pool76_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0063 : BasePool := (.leaf ⟨((-1799, 1780, -7868), (-6668,
    -4865,
    424), (-4540, 6440, 2495)), 1, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0064 : BasePool := (.leaf ⟨((2519, 4840, -6208), (-2792,
    -5545, -5456),
    (-7360, 3760, -55)), 3, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0065 : BasePool := (.node gPool6p76_pool76_part_0063
    gPool6p76_pool76_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0066 : BasePool := (.leaf ⟨((3745, -4916, 5488), (-340,
    -6265, -5380),
    (7360, 2212, -3041)), 1, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0067 : BasePool := (.leaf ⟨((2785, -6940, -3520), (5956,
    -505, 5708),
    (-5008, -4460, 4831)), 4, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0068 : BasePool := (.node gPool6p76_pool76_part_0066
    gPool6p76_pool76_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0069 : BasePool := (.node gPool6p76_pool76_part_0065
    gPool6p76_pool76_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0070 : BasePool := (.leaf ⟨((-4985, -5660, -3380),
    (-4780,
    185, 6740), (-4540, 6020, -3385)), 1, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0071 : BasePool := (.leaf ⟨((3335, 4060, -6380), (4780,
    -6535,
    -1660), (-5860, -3020, -4985)), 4, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0072 : BasePool := (.node gPool6p76_pool76_part_0070
    gPool6p76_pool76_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0073 : BasePool := (.leaf ⟨((-1985, -5480, 5860), (-5048,
    -3839, -5300), (6236, -4852, -2425)), 1, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0074 : BasePool := (.leaf ⟨((7295, 3860, 440), (-1172,
    3079,
    -7580), (-3704, 6628, 3265)), 1, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0075 : BasePool := (.node gPool6p76_pool76_part_0073
    gPool6p76_pool76_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0076 : BasePool := (.node gPool6p76_pool76_part_0072
    gPool6p76_pool76_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0077 : BasePool := (.node gPool6p76_pool76_part_0069
    gPool6p76_pool76_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0078 : BasePool := (.leaf ⟨((2593, 7024,
    -3500), (5824, -4193, -4100), (-5260, -1180, -6265)), 1, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0079 : BasePool := (.leaf ⟨((-4729, -5572,
    3860), (5180, 65, 6440), (-4372, 6104, 3455)), 1, 1, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0080 : BasePool := (.node gPool6p76_pool76_part_0078
    gPool6p76_pool76_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0081 : BasePool := (.leaf ⟨((-4279, -6160,
    -3472), (3472, 1705, -7304), (6160, -5240, 1705)), 1, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0082 : BasePool := (.leaf ⟨((6185, -160, 5480),
    (1504, -7895, -1928), (5272, 2440, -5879)), 1, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0083 : BasePool := (.node gPool6p76_pool76_part_0081
    gPool6p76_pool76_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0084 : BasePool := (.node gPool6p76_pool76_part_0080
    gPool6p76_pool76_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0085 : BasePool := (.leaf ⟨((-7775,
    -140, 2800), (-2156, 5575, -5708), (-1792, -6100, -5281)), 1, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0086 : BasePool := (.leaf ⟨((8095, 1660,
    160), (-1436, 6535, 4852), (848, -4780, 6689)), 1, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0087 : BasePool := (.node gPool6p76_pool76_part_0085
    gPool6p76_pool76_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0088 : BasePool := (.leaf ⟨((-2345, -1160,
    7840), (-7816, -1015, -2488), (1312, -8120, -809)), 1, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0089 : BasePool := (.leaf ⟨((-2887, 2540,
    7316), (-6700, -4735, -1000), (3884, -6280, 3713)), 1, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0090 : BasePool := (.node gPool6p76_pool76_part_0088
    gPool6p76_pool76_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0091 : BasePool := (.node gPool6p76_pool76_part_0087
    gPool6p76_pool76_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0092 : BasePool := (.node gPool6p76_pool76_part_0084
    gPool6p76_pool76_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0093 : BasePool := (.node gPool6p76_pool76_part_0077
    gPool6p76_pool76_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0094 : BasePool := (.leaf ⟨((1721, 3620, -7228), (-7972,
    1985, -904), (1340, 7160, 3905)), 1, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0095 : BasePool := (.leaf ⟨((-5945, 4060, 4060), (-3556,
    1985, -7192), (-4508, -6920, 319)), 1, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0096 : BasePool := (.node gPool6p76_pool76_part_0094
    gPool6p76_pool76_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0097 : BasePool := (.leaf ⟨((3193, 5860, 4876), (4540,
    2785,
    -6320), (-6124, 5120, -2143)), 1, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0098 : BasePool := (.leaf ⟨((-6697, 896, 4760), (-896,
    7753,
    -2720), (-4760, -2720, -6185)), 1, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0099 : BasePool := (.node gPool6p76_pool76_part_0097
    gPool6p76_pool76_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0100 : BasePool := (.node gPool6p76_pool76_part_0096
    gPool6p76_pool76_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0101 : BasePool := (.leaf ⟨((-4025, -6500, -3140), (572,
    -3871, 7280), (-7196, 3328, 2335)), 1, 4,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0102 : BasePool := (.leaf ⟨((-7241, -2912, -2720), (2720,
    -7735, 1040), (-2912, 16, 7735)), 1, 4, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0103 : BasePool := (.node gPool6p76_pool76_part_0101
    gPool6p76_pool76_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0104 : BasePool := (.leaf ⟨((-3655, -2428, 7004), (5860,
    -5729, 1072), (4540, 5440, 4255)), 1, 6, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0105 : BasePool := (.leaf ⟨((7615, -3140, -680), (580,
    -377,
    8236), (-3160, -7636, -127)), 1, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0106 : BasePool := (.node gPool6p76_pool76_part_0104
    gPool6p76_pool76_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0107 : BasePool := (.node gPool6p76_pool76_part_0103
    gPool6p76_pool76_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0108 : BasePool := (.node gPool6p76_pool76_part_0100
    gPool6p76_pool76_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0109 : BasePool := (.leaf ⟨((-4735, -4984, -4588), (4760,
    1535, -6580), (4820, -6412,
    1991)), 1, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0110 : BasePool := (.leaf ⟨((3385, 5524, -5132), (-7540,
    2465, -2320), (-20, 5632, 6049)),
    1, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0111 : BasePool := (.node gPool6p76_pool76_part_0109
    gPool6p76_pool76_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0112 : BasePool := (.leaf ⟨((7039, -2348, -3640), (-3500,
    -7175, -2140), (-2552, 3364,
    -7105)), 2, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0113 : BasePool := (.leaf ⟨((6185, 4760, -2720), (-3944,
    1015, -7192), (-3808, 6680,
    3031)), 2, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0114 : BasePool := (.node gPool6p76_pool76_part_0112
    gPool6p76_pool76_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0115 : BasePool := (.node gPool6p76_pool76_part_0111
    gPool6p76_pool76_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0116 : BasePool := (.leaf ⟨((-7127, 1000, 4064), (4120,
    265,
    7160), (736,
    8200, -727)), 2, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0117 : BasePool := (.leaf ⟨((-545, 340, 8240), (-1396,
    8135,
    -428), (-8128, -1420,
    -479)), 2, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0118 : BasePool := (.node gPool6p76_pool76_part_0116
    gPool6p76_pool76_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0119 : BasePool := (.leaf ⟨((8033, -580, -1856), (-1700,
    1735, -7900), (944, 8060,
    1567)), 2, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0120 : BasePool := (.leaf ⟨((2519, 5720, -5408), (-7592,
    265, -3256), (-2080, 5960,
    5335)), 2, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0121 : BasePool := (.node gPool6p76_pool76_part_0119
    gPool6p76_pool76_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0122 : BasePool := (.node gPool6p76_pool76_part_0118
    gPool6p76_pool76_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0123 : BasePool := (.node gPool6p76_pool76_part_0115
    gPool6p76_pool76_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0124 : BasePool := (.node gPool6p76_pool76_part_0108
    gPool6p76_pool76_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0125 : BasePool := (.node gPool6p76_pool76_part_0093
    gPool6p76_pool76_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0126 : BasePool := (.node gPool6p76_pool76_part_0062
    gPool6p76_pool76_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0127 : BasePool := (.leaf ⟨((-7393, -2320,
    -2876), (3520, -2465, -7060), (1124, -7540, 3193)), 2, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0128 : BasePool := (.leaf ⟨((-6535, -4060,
    -3020), (-4196, 7105, -472), (2828, 1160, -7679)), 2, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0129 : BasePool := (.node gPool6p76_pool76_part_0127
    gPool6p76_pool76_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0130 : BasePool := (.leaf ⟨((-2785, 3140,
    7120), (-6940, -4423, -764), (3520, -6236, 4127)), 2, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0131 : BasePool := (.leaf ⟨((-4865, 4084,
    5288), (-4340, -6905, 1340), (5080, -1988, 6209)), 2, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0132 : BasePool := (.node gPool6p76_pool76_part_0130
    gPool6p76_pool76_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0133 : BasePool := (.node gPool6p76_pool76_part_0129
    gPool6p76_pool76_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0134 : BasePool := (.leaf ⟨((6215, -2836, -4652), (-2540,
    4735, -6280), (4820, 6152, 2689)), 2, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0135 : BasePool := (.leaf ⟨((4673, 5764, -3640), (-2236,
    -2873, -7420), (-6440, 5180, -65)), 3, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0136 : BasePool := (.node gPool6p76_pool76_part_0134
    gPool6p76_pool76_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0137 : BasePool := (.leaf ⟨((-3625, -7400, -640), (7192,
    -3319, -2360), (1856, -1592, 7895)), 3, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0138 : BasePool := (.leaf ⟨((4663, 5984, 3280), (5216,
    -5687, 2960), (4400, 400, -6985)), 3, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0139 : BasePool := (.node gPool6p76_pool76_part_0137
    gPool6p76_pool76_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0140 : BasePool := (.node gPool6p76_pool76_part_0136
    gPool6p76_pool76_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0141 : BasePool := (.node gPool6p76_pool76_part_0133
    gPool6p76_pool76_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0142 : BasePool := (.leaf ⟨((-4423, -6380, -2836),
    (-1420,
    -2465, 7760), (-6836, 4640, 223)), 3, 3,
    1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0143 : BasePool := (.leaf ⟨((-7945, 1960, 1160), (2264,
    7255, 3248), (-248, 3440, -7511)), 3, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0144 : BasePool := (.node gPool6p76_pool76_part_0142
    gPool6p76_pool76_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0145 : BasePool := (.leaf ⟨((7801, -2668, 580), (2260,
    7295,
    3160), (-1532, -2824, 7615)), 3, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0146 : BasePool := (.leaf ⟨((-8159, 812, -1040), (140,
    -5945, -5740), (-1312, -5684, 5855)), 3, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0147 : BasePool := (.node gPool6p76_pool76_part_0145
    gPool6p76_pool76_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0148 : BasePool := (.node gPool6p76_pool76_part_0144
    gPool6p76_pool76_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0149 : BasePool := (.leaf ⟨((7615, -2104, 2428), (-2360,
    575, 7900), (-2180, -7972, -71)), 3, 5, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0150 : BasePool := (.leaf ⟨((8225, 784, 212), (-640,
    7585,
    -3220), (-500, 3188, 7609)), 3, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0151 : BasePool := (.node gPool6p76_pool76_part_0149
    gPool6p76_pool76_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0152 : BasePool := (.leaf ⟨((6727, -4540, -1564), (4060,
    6815, -2320), (2564, 1120, 7777)), 4, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0153 : BasePool := (.leaf ⟨((-6815, -4060, -2320),
    (-4676,
    5945, 3332), (32, 4060, -7199)), 4, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0154 : BasePool := (.node gPool6p76_pool76_part_0152
    gPool6p76_pool76_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0155 : BasePool := (.node gPool6p76_pool76_part_0151
    gPool6p76_pool76_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0156 : BasePool := (.node gPool6p76_pool76_part_0148
    gPool6p76_pool76_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0157 : BasePool := (.node gPool6p76_pool76_part_0141
    gPool6p76_pool76_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0158 : BasePool := (.leaf ⟨((7199, -3332, 2320), (-4060,
    -5945, 4060), (32, -4676,
    -6815)), 4, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0159 : BasePool := (.leaf ⟨((6185, 5032, 2176), (-680,
    -2551, 7832), (5440, -6040, -1495)),
    4, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0160 : BasePool := (.node gPool6p76_pool76_part_0158
    gPool6p76_pool76_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0161 : BasePool := (.leaf ⟨((-4535, 4640, 5120), (4640,
    6583, -1856), (-5120, 1856,
    -6217)), 4, 5, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0162 : BasePool := (.leaf ⟨((7175, 388, 4084), (4100,
    -959,
    -7112), (140, 8200, -1025)),
    4, 5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0163 : BasePool := (.node gPool6p76_pool76_part_0161
    gPool6p76_pool76_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0164 : BasePool := (.node gPool6p76_pool76_part_0160
    gPool6p76_pool76_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0165 : BasePool := (.leaf ⟨((-841, 7888, 2320), (2320,
    2465,
    -7540), (-7888, -116,
    -2465)), 4, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0166 : BasePool := (.leaf ⟨((-55, -3760, 7360), (-8240,
    -545, -340), (640, -7340, -3745)),
    2, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0167 : BasePool := (.node gPool6p76_pool76_part_0165
    gPool6p76_pool76_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0168 : BasePool := (.leaf ⟨((-1677, -7470, 3114), (-6786,
    -435, -4698), (4410, -3510,
    -6045)), 0, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0169 : BasePool := (.leaf ⟨((-5335, -640, -6280), (6016,
    1975, -5312), (1912, -8000,
    -809)), 1, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0170 : BasePool := (.node gPool6p76_pool76_part_0168
    gPool6p76_pool76_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0171 : BasePool := (.node gPool6p76_pool76_part_0167
    gPool6p76_pool76_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0172 : BasePool := (.node gPool6p76_pool76_part_0164
    gPool6p76_pool76_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0173 : BasePool := (.leaf ⟨((479, 3500, -7472), (-2572,
    7175,
    3196), (7840, 2140, 1505)), 2, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0174 : BasePool := (.leaf ⟨((-5545, -4840, 3760), (4456,
    -6665, -2008),
    (4208, 680, 7081)), 2, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0175 : BasePool := (.node gPool6p76_pool76_part_0173
    gPool6p76_pool76_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0176 : BasePool := (.leaf ⟨((-3193, -7060, -2876), (7540,
    -2465,
    -2320), (1124, -3520, 7393)), 2, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0177 : BasePool := (.leaf ⟨((-7111, -3100, -2852), (2852,
    575,
    -7736), (3100, -7640, 575)), 2, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0178 : BasePool := (.node gPool6p76_pool76_part_0176
    gPool6p76_pool76_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0179 : BasePool := (.node gPool6p76_pool76_part_0175
    gPool6p76_pool76_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0180 : BasePool := (.leaf ⟨((-5215, -2272, -5996),
    (-4720, -3871, 5572), (-4340, 6940, 1145)), 2, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0181 : BasePool := (.leaf ⟨((4105, 6440, 3160), (3944,
    1015, -7192), (-5992, 5080, -2569)), 3, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0182 : BasePool := (.node gPool6p76_pool76_part_0180
    gPool6p76_pool76_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0183 : BasePool := (.leaf ⟨((-4423, -6980, 164),
    (3940, -2335, 6880), (-5764, 3760, 4577)), 3, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0184 : BasePool := (.leaf ⟨((-6905, 1340, -4340),
    (-1988, 6209, 5080), (4084, 5288, -4865)), 3, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0185 : BasePool := (.node gPool6p76_pool76_part_0183
    gPool6p76_pool76_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0186 : BasePool := (.node gPool6p76_pool76_part_0182
    gPool6p76_pool76_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0187 : BasePool := (.node gPool6p76_pool76_part_0179
    gPool6p76_pool76_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0188 : BasePool := (.node gPool6p76_pool76_part_0172
    gPool6p76_pool76_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0189 : BasePool := (.node gPool6p76_pool76_part_0157
    gPool6p76_pool76_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0190 : BasePool := (.leaf ⟨((385, 5240, -6380), (-3080,
    6017, 4756), (7660, 2156, 2233)), 3, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0191 : BasePool := (.leaf ⟨((505, -7732, -2876), (-8140,
    1,
    -1432), (1340, 2920, -7615)), 3, 5, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0192 : BasePool := (.node gPool6p76_pool76_part_0190
    gPool6p76_pool76_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0193 : BasePool := (.leaf ⟨((-841, 2320, 7888), (7312,
    -3415, 1784), (3760, 7160, -1705)), 4, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0194 : BasePool := (.leaf ⟨((-4991, 1388, 6440), (-6100,
    -4025, -3860), (2488, -7084, 3455)), 4, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0195 : BasePool := (.node gPool6p76_pool76_part_0193
    gPool6p76_pool76_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0196 : BasePool := (.node gPool6p76_pool76_part_0192
    gPool6p76_pool76_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0197 : BasePool := (.leaf ⟨((-6815, -580, 4640), (-1828,
    7879, -1700), (-4304, -2428, -6625)), 4, 4, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0198 : BasePool := (.leaf ⟨((3415, 6224, 4232), (-3760,
    -2615, 6880), (6520, -4768, 1751)), 4, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0199 : BasePool := (.node gPool6p76_pool76_part_0197
    gPool6p76_pool76_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0200 : BasePool := (.leaf ⟨((575, 5860, 5800), (-7076,
    3335,
    -2668), (-4232, -4780, 5249)), 4, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0201 : BasePool := (.leaf ⟨((-1607, 7580, 2876), (-6980,
    -2785, 3440), (4124, -1760, 6943)), 4, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0202 : BasePool := (.node gPool6p76_pool76_part_0200
    gPool6p76_pool76_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0203 : BasePool := (.node gPool6p76_pool76_part_0199
    gPool6p76_pool76_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0204 : BasePool := (.node gPool6p76_pool76_part_0196
    gPool6p76_pool76_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0205 : BasePool := (.leaf ⟨((4897, -6496, 1460), (1904,
    3103, 7420), (-6380, -4060, 3335)),
    4, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0206 : BasePool := (.leaf ⟨((263, 7580, -3284), (1700,
    -3265, -7400), (-8084, -440, -1663)), 2, 3,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0207 : BasePool := (.node gPool6p76_pool76_part_0205
    gPool6p76_pool76_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0208 : BasePool := (.leaf ⟨((2975, 2300, -7360), (2300,
    7265, 3200), (7360, -3200, 1975)), 1, 0,
    13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0209 : BasePool := (.leaf ⟨((3335, -5684, 4988), (-7340,
    -3745, 640), (1820, -4688, -6559)), 3, 5, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0210 : BasePool := (.node gPool6p76_pool76_part_0208
    gPool6p76_pool76_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0211 : BasePool := (.node gPool6p76_pool76_part_0207
    gPool6p76_pool76_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0212 : BasePool := (.leaf ⟨((-5715, -5706, 1758), (-2730,
    333, -7794), (5310, -5970,
    -2115)), 0, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0213 : BasePool := (.leaf ⟨((4221, 6990, 1278), (5310,
    -2115, -5970), (-4722, 3870,
    -5571)), 0, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0214 : BasePool := (.node gPool6p76_pool76_part_0212
    gPool6p76_pool76_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0215 : BasePool := (.leaf ⟨((3123, 186, 7650), (2250,
    7875,
    -1110), (-7314, 2502,
    2925)), 0, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0216 : BasePool := (.leaf ⟨((449, -1180, 8168), (-932,
    -8135, -1124), (8200, -860, -575)),
    1, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0217 : BasePool := (.node gPool6p76_pool76_part_0215
    gPool6p76_pool76_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0218 : BasePool := (.node gPool6p76_pool76_part_0214
    gPool6p76_pool76_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0219 : BasePool := (.node gPool6p76_pool76_part_0211
    gPool6p76_pool76_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0220 : BasePool := (.node gPool6p76_pool76_part_0204
    gPool6p76_pool76_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0221 : BasePool := (.leaf ⟨((2815, -4904, 6028), (-7640,
    -575,
    3100), (-1420, -6628, -4729)), 1, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0222 : BasePool := (.leaf ⟨((6727, -4540, 1564), (4060,
    6815,
    2320), (-2564, -1120, 7777)), 3, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0223 : BasePool := (.node gPool6p76_pool76_part_0221
    gPool6p76_pool76_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0224 : BasePool := (.leaf ⟨((8033, 580, 1856), (1700,
    1735,
    -7900), (-944, 8060, 1567)), 3, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0225 : BasePool := (.leaf ⟨((-5161, 448, 6440), (4480,
    6185,
    3160),
    (-4648, 5464, -4105)), 3, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0226 : BasePool := (.node gPool6p76_pool76_part_0224
    gPool6p76_pool76_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0227 : BasePool := (.node gPool6p76_pool76_part_0223
    gPool6p76_pool76_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0228 : BasePool := (.leaf ⟨((-7225, -3140, 2500), (-1436,
    -2785, -7648), (3748, -7120, 1889)), 4, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0229 : BasePool := (.leaf ⟨((1663, 440, 8084), (7400,
    3265,
    -1700), (-3284, 7580, 263)), 4, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0230 : BasePool := (.node gPool6p76_pool76_part_0228
    gPool6p76_pool76_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0231 : BasePool := (.leaf ⟨((-1985, 5480, -5860), (5048,
    -3839,
    -5300), (-6236, -4852, -2425)), 4, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0232 : BasePool := (.leaf ⟨((3625, 1856, -7192), (640,
    7895,
    2360), (7400, -1592, 3319)), 4, 5, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0233 : BasePool := (.node gPool6p76_pool76_part_0231
    gPool6p76_pool76_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0234 : BasePool := (.node gPool6p76_pool76_part_0230
    gPool6p76_pool76_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0235 : BasePool := (.node gPool6p76_pool76_part_0227
    gPool6p76_pool76_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0236 : BasePool := (.leaf ⟨((7415, 3416,
    1288), (1960, -6185, 5120), (3080, -4288, -6359)), 2, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0237 : BasePool := (.leaf ⟨((8225, -812, -16),
    (500, 5191, -6412), (640, 6380, 5215)), 3, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0238 : BasePool := (.node gPool6p76_pool76_part_0236
    gPool6p76_pool76_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0239 : BasePool := (.leaf ⟨((-1505, -7840, -2140),
    (976, -2335, 7868), (-8068, 1180, 1351)), 4, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0240 : BasePool := (.leaf ⟨((1991, 6412, 4820), (-6580,
    -1535, 4760), (4588, -4984, 4735)), 3, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0241 : BasePool := (.node gPool6p76_pool76_part_0239
    gPool6p76_pool76_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0242 : BasePool := (.node gPool6p76_pool76_part_0238
    gPool6p76_pool76_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0243 : BasePool := (.leaf ⟨((2233, 6380,
    4756), (4060, 3335, -6380), (-6844, 4060, -2233)), 3, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0244 : BasePool := (.leaf ⟨((-3415, 1784,
    -7312), (-7160, 1705, 3760), (2320, 7888, 841)), 1, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0245 : BasePool := (.node gPool6p76_pool76_part_0243
    gPool6p76_pool76_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0246 : BasePool := (.leaf ⟨((-5335, 1912,
    6016), (-6280, -809, -5312), (-640, -8000, 1975)), 4, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0247 : BasePool := (.leaf ⟨((-2785, 2332,
    -7424), (-580, 7801, 2668), (7760, 1420, -2465)), 4, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0248 : BasePool := (.node gPool6p76_pool76_part_0246
    gPool6p76_pool76_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0249 : BasePool := (.node gPool6p76_pool76_part_0245
    gPool6p76_pool76_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0250 : BasePool := (.node gPool6p76_pool76_part_0242
    gPool6p76_pool76_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0251 : BasePool := (.node gPool6p76_pool76_part_0235
    gPool6p76_pool76_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0252 : BasePool := (.node gPool6p76_pool76_part_0220
    gPool6p76_pool76_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0253 : BasePool := (.node gPool6p76_pool76_part_0189
    gPool6p76_pool76_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0254 : BasePool := (.node gPool6p76_pool76_part_0126
    gPool6p76_pool76_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0255 : BasePool := (.leaf ⟨((3213, -1650, -7434), (1134,
    -7875, 2238), (-7530, -1890,
    -2835)), 0, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0256 : BasePool := (.leaf ⟨((-3905, -7160, 1340), (5240,
    -1705, 6160), (-5060, 3760,
    5345)), 2, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0257 : BasePool := (.node gPool6p76_pool76_part_0255
    gPool6p76_pool76_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0258 : BasePool := (.leaf ⟨((-1607, -6980, -4124),
    (-7580,
    2785, -1760), (2876,
    3440, -6943)), 1, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0259 : BasePool := (.leaf ⟨((-641, -812, 8200), (-5740,
    5945, 140), (-5912, -5684,
    -1025)), 1, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0260 : BasePool := (.node gPool6p76_pool76_part_0258
    gPool6p76_pool76_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0261 : BasePool := (.node gPool6p76_pool76_part_0257
    gPool6p76_pool76_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0262 : BasePool := (.leaf ⟨((1271, 8072, -1240), (7160,
    -1705, -3760),
    (-3928, -496, -7255)), 1, 4, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0263 : BasePool := (.leaf ⟨((2135, 368, 7976), (4720,
    6601,
    -1568), (-6440,
    4960, 1495)), 1, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0264 : BasePool := (.node gPool6p76_pool76_part_0262
    gPool6p76_pool76_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0265 : BasePool := (.leaf ⟨((-6209, -1340, 5288), (-1988,
    -6905, -4084),
    (5080, -4340, 4865)), 2, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0266 : BasePool := (.leaf ⟨((-8063, -20, -1816), (340,
    -8135, -1420),
    (-1784, -1460, 7937)), 2, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0267 : BasePool := (.node gPool6p76_pool76_part_0265
    gPool6p76_pool76_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0268 : BasePool := (.node gPool6p76_pool76_part_0264
    gPool6p76_pool76_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0269 : BasePool := (.node gPool6p76_pool76_part_0261
    gPool6p76_pool76_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0270 : BasePool := (.leaf ⟨((-3415, -2440, 7120),
    (-6920, -2057, -4024), (2960, -7624, -1193)), 2, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0271 : BasePool := (.leaf ⟨((3265, -7580, 440),
    (-1700, -263, 8084), (-7400, -3284, -1663)), 2, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0272 : BasePool := (.node gPool6p76_pool76_part_0270
    gPool6p76_pool76_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0273 : BasePool := (.leaf ⟨((-6185, -3944,
    -3808), (-4760, 1015, 6680), (-2720, 7192, -3031)), 2, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0274 : BasePool := (.leaf ⟨((-7265, -1180,
    3760), (2300, -7673, 2036), (3200, 2836, 7073)), 3, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0275 : BasePool := (.node gPool6p76_pool76_part_0273
    gPool6p76_pool76_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0276 : BasePool := (.node gPool6p76_pool76_part_0272
    gPool6p76_pool76_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0277 : BasePool := (.leaf ⟨((-2815, -7160, -3020), (-776,
    3455, -7468), (7732, -2260, -1849)), 4, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0278 : BasePool := (.leaf ⟨((3265, 3080, -6940), (-6328,
    -3071, -4340), (-4196, 7028, 1145)), 4, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0279 : BasePool := (.node gPool6p76_pool76_part_0277
    gPool6p76_pool76_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0280 : BasePool := (.leaf ⟨((-8135, 428, -1396), (-1420,
    -479, 8128), (340, 8240, 545)), 4, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0281 : BasePool := (.leaf ⟨((505, 2876, 7732), (-1340,
    -7615, 2920), (8140, -1432, 1)), 3, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0282 : BasePool := (.node gPool6p76_pool76_part_0280
    gPool6p76_pool76_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0283 : BasePool := (.node gPool6p76_pool76_part_0279
    gPool6p76_pool76_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0284 : BasePool := (.node gPool6p76_pool76_part_0276
    gPool6p76_pool76_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0285 : BasePool := (.node gPool6p76_pool76_part_0269
    gPool6p76_pool76_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0286 : BasePool := (.leaf ⟨((-6535, 4780, 1660), (4852,
    6689, -160), (-1436, 848, -8095)), 4, 4,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0287 : BasePool := (.leaf ⟨((6665, 4280, 2360), (-2360,
    6313, -4784), (-4280, 3184, 6313)), 1, 6, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0288 : BasePool := (.node gPool6p76_pool76_part_0286
    gPool6p76_pool76_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0289 : BasePool := (.leaf ⟨((2569, -7192, -3160), (-5080,
    1015, -6440), (5992, 3944, -4105)), 4, 4,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0290 : BasePool := (.leaf ⟨((-7687, 2684, 1420), (-316,
    3137, -7640), (-3020, -7160, -2815)), 2, 1, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0291 : BasePool := (.node gPool6p76_pool76_part_0289
    gPool6p76_pool76_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0292 : BasePool := (.node gPool6p76_pool76_part_0288
    gPool6p76_pool76_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0293 : BasePool := (.leaf ⟨((-5879, -328, 5800), (-4280,
    -5335, -4640), (3928, -6304,
    3625)), 3, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0294 : BasePool := (.leaf ⟨((545, 340, -8240), (7412,
    -3641,
    340), (-3616, -7412, -545)),
    4, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0295 : BasePool := (.node gPool6p76_pool76_part_0293
    gPool6p76_pool76_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0296 : BasePool := (.leaf ⟨((-4295, 6668, 2324), (7060,
    4001, 1568), (140, 2800, -7775)),
    4, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0297 : BasePool := (.leaf ⟨((8095, 1436, 848), (1660,
    -6535,
    -4780), (-160, 4852, -6689)), 4, 5,
    19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0298 : BasePool := (.node gPool6p76_pool76_part_0296
    gPool6p76_pool76_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0299 : BasePool := (.node gPool6p76_pool76_part_0295
    gPool6p76_pool76_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0300 : BasePool := (.node gPool6p76_pool76_part_0292
    gPool6p76_pool76_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0301 : BasePool := (.leaf ⟨((3233, 6100, -4544), (-5300,
    -1735, -6100), (-5456,
    5300, 3233)), 4, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0302 : BasePool := (.leaf ⟨((-4823, -800, 6664), (2720,
    -7735, 1040), (6136, 2800,
    4777)), 1, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0303 : BasePool := (.node gPool6p76_pool76_part_0301
    gPool6p76_pool76_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0304 : BasePool := (.leaf ⟨((8135, -580, -1340), (-860,
    -8033, -1744), (-1180,
    1856, -7967)), 2, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0305 : BasePool := (.leaf ⟨((7361, -1700, 3352), (-3548,
    -5575, 4964), (1240, -5860,
    -5695)), 4, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0306 : BasePool := (.node gPool6p76_pool76_part_0304
    gPool6p76_pool76_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0307 : BasePool := (.node gPool6p76_pool76_part_0303
    gPool6p76_pool76_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0308 : BasePool := (.leaf ⟨((-2233, 6844, -4060), (-4756,
    2233, 6380),
    (6380, 4060, 3335)), 3, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0309 : BasePool := (.leaf ⟨((3265, -3080, 6940), (6328,
    -3071, -4340), (4196,
    7028, 1145)), 1, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0310 : BasePool := (.node gPool6p76_pool76_part_0308
    gPool6p76_pool76_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0311 : BasePool := (.leaf ⟨((-8263, 140, 116), (-140,
    -1535,
    -8120), (-116,
    -8120, 1537)), 1, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0312 : BasePool := (.leaf ⟨((65, -1540, 8120), (2044,
    -7865,
    -1508), (8008, 2020,
    319)), 1, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0313 : BasePool := (.node gPool6p76_pool76_part_0311
    gPool6p76_pool76_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0314 : BasePool := (.node gPool6p76_pool76_part_0310
    gPool6p76_pool76_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0315 : BasePool := (.node gPool6p76_pool76_part_0307
    gPool6p76_pool76_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0316 : BasePool := (.node gPool6p76_pool76_part_0300
    gPool6p76_pool76_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0317 : BasePool := (.node gPool6p76_pool76_part_0285
    gPool6p76_pool76_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0318 : BasePool := (.leaf ⟨((-1663, 8084, 440),
    (-3284, -263, -7580), (-7400, -1700, 3265)), 1, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0319 : BasePool := (.leaf ⟨((5129, 728, 6440), (-6440,
    1495, 4960), (-728, -8096, 1495)), 1, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0320 : BasePool := (.node gPool6p76_pool76_part_0318
    gPool6p76_pool76_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0321 : BasePool := (.leaf ⟨((8033, -1744, 860), (-1856,
    -7967, 1180), (580, -1340, -8135)), 1, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0322 : BasePool := (.leaf ⟨((3905, -4924, -5368), (-5060,
    -6215, 2020), (-5240, 2332, -5951)), 1, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0323 : BasePool := (.node gPool6p76_pool76_part_0321
    gPool6p76_pool76_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0324 : BasePool := (.node gPool6p76_pool76_part_0320
    gPool6p76_pool76_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0325 : BasePool := (.leaf ⟨((4865, 1736,
    6452), (-5960, 4735, 3220), (-3020, -6548, 4039)), 1, 6, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0326 : BasePool := (.leaf ⟨((-4897, 1904,
    -6380), (-6496, -3103, 4060), (-1460, 7420, 3335)), 2, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0327 : BasePool := (.node gPool6p76_pool76_part_0325
    gPool6p76_pool76_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0328 : BasePool := (.leaf ⟨((4537,
    -6884, -580), (-5884, -3487, -4640), (3620, 2960, -6815)), 2, 1, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0329 : BasePool := (.leaf ⟨((-4735,
    4820, -4760), (-4588, 1991, 6580), (4984, 6412, 1535)), 2, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0330 : BasePool := (.node gPool6p76_pool76_part_0328
    gPool6p76_pool76_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0331 : BasePool := (.node gPool6p76_pool76_part_0327
    gPool6p76_pool76_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0332 : BasePool := (.node gPool6p76_pool76_part_0324
    gPool6p76_pool76_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0333 : BasePool := (.leaf ⟨((-7711, -2848, -860), (400,
    1375, -8140), (2948, -7636, -1145)), 2, 1, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0334 : BasePool := (.leaf ⟨((6817, -4640, -556), (1040,
    2465, -7820), (4556, 6380, 2617)), 2, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0335 : BasePool := (.node gPool6p76_pool76_part_0333
    gPool6p76_pool76_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0336 : BasePool := (.leaf ⟨((7801, 2260, 1532), (-2668,
    7295, 2824), (-580, -3160, 7615)), 2, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0337 : BasePool := (.leaf ⟨((6569, 2408, -4400), (280,
    -7415, -3640), (-5008, 2744, -5975)), 2, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0338 : BasePool := (.node gPool6p76_pool76_part_0336
    gPool6p76_pool76_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0339 : BasePool := (.node gPool6p76_pool76_part_0335
    gPool6p76_pool76_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0340 : BasePool := (.leaf ⟨((-4735, -3220, -5960),
    (-6548,
    4039, 3020), (1736, 6452, -4865)), 2, 4, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0341 : BasePool := (.leaf ⟨((8183, -1144, -200), (-56,
    1033,
    -8200), (1160, 8120, 1015)), 2, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0342 : BasePool := (.node gPool6p76_pool76_part_0340
    gPool6p76_pool76_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0343 : BasePool := (.leaf ⟨((-6185, -5216, 1688), (-4640,
    3625, -5800), (2920, -5288, -5641)), 2, 6, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0344 : BasePool := (.leaf ⟨((5345, 4124, 4768), (-5060,
    6535, 20), (-3760, -2932, 6751)), 2, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0345 : BasePool := (.node gPool6p76_pool76_part_0343
    gPool6p76_pool76_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0346 : BasePool := (.node gPool6p76_pool76_part_0342
    gPool6p76_pool76_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0347 : BasePool := (.node gPool6p76_pool76_part_0339
    gPool6p76_pool76_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0348 : BasePool := (.node gPool6p76_pool76_part_0332
    gPool6p76_pool76_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0349 : BasePool := (.leaf ⟨((-4345, 6692, -2156), (-4060,
    -319, 7192), (5740, 4840,
    3455)), 2, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0350 : BasePool := (.leaf ⟨((1495, -7976, 1568), (6440,
    2135, 4720), (-4960, 368, 6601)),
    2, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0351 : BasePool := (.node gPool6p76_pool76_part_0349
    gPool6p76_pool76_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0352 : BasePool := (.leaf ⟨((-6017, -4756, -3080), (2156,
    2233, -7660), (5240, -6380,
    -385)), 3, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0353 : BasePool := (.leaf ⟨((7673, 2764, 1340), (-2164,
    7423, -2920), (-2180, 2360, 7615)),
    3, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0354 : BasePool := (.node gPool6p76_pool76_part_0352
    gPool6p76_pool76_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0355 : BasePool := (.node gPool6p76_pool76_part_0351
    gPool6p76_pool76_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0356 : BasePool := (.leaf ⟨((7417, 140, -3644), (3020,
    -4865, 5960), (-2044,
    -6680, -4417)), 3, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0357 : BasePool := (.leaf ⟨((-647, -6220, 5404), (-4340,
    4865, 5080), (-7004,
    -2440, -3647)), 3, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0358 : BasePool := (.node gPool6p76_pool76_part_0356
    gPool6p76_pool76_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0359 : BasePool := (.leaf ⟨((6049, -2320, -5132), (-5632,
    -2465, -5524),
    (20, 7540, -3385)), 3, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0360 : BasePool := (.leaf ⟨((1351, -8068, 1180), (2140,
    1505, 7840), (-7868,
    -976, 2335)), 3, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0361 : BasePool := (.node gPool6p76_pool76_part_0359
    gPool6p76_pool76_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0362 : BasePool := (.node gPool6p76_pool76_part_0358
    gPool6p76_pool76_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0363 : BasePool := (.node gPool6p76_pool76_part_0355
    gPool6p76_pool76_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0364 : BasePool := (.leaf ⟨((959, -7112, 4100), (-8200,
    -1025,
    140), (388, -4084, -7175)), 3, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0365 : BasePool := (.leaf ⟨((4735, -6700, 1000), (6740,
    4537, -1516),
    (680, 1684, 8063)), 3, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0366 : BasePool := (.node gPool6p76_pool76_part_0364
    gPool6p76_pool76_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0367 : BasePool := (.leaf ⟨((2785, 1616, 7612), (-160,
    8095,
    -1660),
    (-7780, 412, 2759)), 3, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0368 : BasePool := (.leaf ⟨((6215, 2836, 4652), (2540,
    4735,
    -6280), (-4820,
    6152, 2689)), 3, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0369 : BasePool := (.node gPool6p76_pool76_part_0367
    gPool6p76_pool76_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0370 : BasePool := (.node gPool6p76_pool76_part_0366
    gPool6p76_pool76_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0371 : BasePool := (.leaf ⟨((-3905, 7160, 1340), (7192,
    4031, -580),
    (-1156, 892, -8135)), 4, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0372 : BasePool := (.leaf ⟨((-6185, -4480, -3160), (448,
    -5161, 6440),
    (-5464, 4648, 4105)), 4, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0373 : BasePool := (.node gPool6p76_pool76_part_0371
    gPool6p76_pool76_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0374 : BasePool := (.leaf ⟨((-5641, 5800, -1688), (5288,
    3625,
    -5216), (-2920, -4640, -6185)), 4, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0375 : BasePool := (.leaf ⟨((-7127, -3520, 2264), (640,
    -5335,
    -6280), (4136, -5240, 4873)), 4, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0376 : BasePool := (.node gPool6p76_pool76_part_0374
    gPool6p76_pool76_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0377 : BasePool := (.node gPool6p76_pool76_part_0373
    gPool6p76_pool76_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0378 : BasePool := (.node gPool6p76_pool76_part_0370
    gPool6p76_pool76_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0379 : BasePool := (.node gPool6p76_pool76_part_0363
    gPool6p76_pool76_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0380 : BasePool := (.node gPool6p76_pool76_part_0348
    gPool6p76_pool76_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0381 : BasePool := (.node gPool6p76_pool76_part_0317
    gPool6p76_pool76_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0382 : BasePool := (.leaf ⟨((457, -7840, 2576), (-1120,
    -2615, -7760), (8176, 80, -1207)), 4, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0383 : BasePool := (.leaf ⟨((-7465, -1760, -3080), (2464,
    -7735, -1552), (-2552, -2320, 7511)), 4, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0384 : BasePool := (.node gPool6p76_pool76_part_0382
    gPool6p76_pool76_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0385 : BasePool := (.leaf ⟨((-6905, -4540, 140), (1796,
    -2495, 7672), (-4172, 6440, 3071)), 4, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0386 : BasePool := (.leaf ⟨((-5897, -3640, -4504), (3080,
    -7415, 1960), (-4904, -280, 6647)), 4, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0387 : BasePool := (.node gPool6p76_pool76_part_0385
    gPool6p76_pool76_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0388 : BasePool := (.node gPool6p76_pool76_part_0384
    gPool6p76_pool76_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0389 : BasePool := (.leaf ⟨((-4729, 5572, -3860), (-5180,
    65, 6440), (4372, 6104, 3455)), 4, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0390 : BasePool := (.leaf ⟨((-2345, 6968, 3776), (-3640,
    2551, -6968), (-7040, -3640, 2345)), 4, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0391 : BasePool := (.node gPool6p76_pool76_part_0389
    gPool6p76_pool76_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0392 : BasePool := (.leaf ⟨((7105, 3944, 1508), (-3640,
    4225, 6100), (2140, -5908, 5369)), 4, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0393 : BasePool := (.leaf ⟨((-7105, -3812, 1816), (-4060,
    5191, -4988), (1160, -5180, -6335)), 4, 6, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0394 : BasePool := (.node gPool6p76_pool76_part_0392
    gPool6p76_pool76_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0395 : BasePool := (.node gPool6p76_pool76_part_0391
    gPool6p76_pool76_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0396 : BasePool := (.node gPool6p76_pool76_part_0388
    gPool6p76_pool76_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0397 : BasePool := (.leaf ⟨((-55, 3760, -7360), (8240,
    -545,
    -340), (-640, -7340, -3745)),
    3, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0398 : BasePool := (.leaf ⟨((5249, 6380, -232), (2068,
    -1415, 7876), (6040, -5060, -2495)), 1, 3,
    9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0399 : BasePool := (.node gPool6p76_pool76_part_0397
    gPool6p76_pool76_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0400 : BasePool := (.leaf ⟨((5729, -5860, -1072), (2428,
    3655, -7004), (5440, 4540, 4255)), 1, 3,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0401 : BasePool := (.leaf ⟨((-7777, 2020, -1936), (-1540,
    -7865, -2020), (-2336, -1540, 7777)), 3, 2, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0402 : BasePool := (.node gPool6p76_pool76_part_0400
    gPool6p76_pool76_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0403 : BasePool := (.node gPool6p76_pool76_part_0399
    gPool6p76_pool76_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0404 : BasePool := (.leaf ⟨((6521, 2428, 4460), (5060,
    -2495, -6040), (-428, 7496, -3455)),
    3, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0405 : BasePool := (.leaf ⟨((6435, -2730, -4410), (1386,
    7677, -2730), (4998, 1386, 6435)), 0, 4,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0406 : BasePool := (.node gPool6p76_pool76_part_0404
    gPool6p76_pool76_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0407 : BasePool := (.leaf ⟨((2297, -4196, 6740), (-7804,
    97,
    2720), (-1460, -7120, -3935)), 3, 4,
    14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0408 : BasePool := (.leaf ⟨((-3625, -4640, 5800), (7424,
    -2465, 2668), (232, 6380, 5249)), 4, 3, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0409 : BasePool := (.node gPool6p76_pool76_part_0407
    gPool6p76_pool76_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0410 : BasePool := (.node gPool6p76_pool76_part_0406
    gPool6p76_pool76_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0411 : BasePool := (.node gPool6p76_pool76_part_0403
    gPool6p76_pool76_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0412 : BasePool := (.node gPool6p76_pool76_part_0396
    gPool6p76_pool76_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0413 : BasePool := (.leaf ⟨((-5795, -190, -5890), (1634,
    7885, -1862), (5662,
    -2470, -5491)), 4, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0414 : BasePool := (.leaf ⟨((2015, -6700, 4400), (-6100,
    -4225, -3640), (5200,
    -2360, -5975)), 1, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0415 : BasePool := (.node gPool6p76_pool76_part_0413
    gPool6p76_pool76_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0416 : BasePool := (.leaf ⟨((1991, -6580, -4588), (-6412,
    1535, -4984),
    (4820, 4760, -4735)), 1, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0417 : BasePool := (.leaf ⟨((-5825, 3676, -4568), (-860,
    -6905, -4460),
    (-5800, -2668, 5249)), 1, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0418 : BasePool := (.node gPool6p76_pool76_part_0416
    gPool6p76_pool76_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0419 : BasePool := (.node gPool6p76_pool76_part_0415
    gPool6p76_pool76_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0420 : BasePool := (.leaf ⟨((833, 4540, -6856), (-7420,
    3385, 1340), (3544, 6020, 4417)), 3, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0421 : BasePool := (.leaf ⟨((-3071, 4340, 6328), (-7028,
    1145,
    -4196), (-3080, -6940, 3265)), 3, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0422 : BasePool := (.node gPool6p76_pool76_part_0420
    gPool6p76_pool76_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0423 : BasePool := (.leaf ⟨((-575, -5800, 5860), (5608,
    4031, 4540), (-6044, 4292, 3655)), 3, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0424 : BasePool := (.leaf ⟨((1735, 7340, -3380), (580,
    3335,
    7540), (8060, -1820, 185)), 3, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0425 : BasePool := (.node gPool6p76_pool76_part_0423
    gPool6p76_pool76_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0426 : BasePool := (.node gPool6p76_pool76_part_0422
    gPool6p76_pool76_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0427 : BasePool := (.node gPool6p76_pool76_part_0419
    gPool6p76_pool76_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0428 : BasePool := (.leaf ⟨((-3027, 5886,
    4950), (-270, 5235, -6390), (-7686, -2502, -1725)), 0, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0429 : BasePool := (.leaf ⟨((4537, -580,
    -6884), (-3620, 6815, -2960), (5884, 4640, 3487)), 3, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0430 : BasePool := (.node gPool6p76_pool76_part_0428
    gPool6p76_pool76_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0431 : BasePool := (.leaf ⟨((6185,
    -4760, 2720), (3944, 1015, -7192), (3808, 6680, 3031)), 3, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0432 : BasePool := (.leaf ⟨((6815, 4480,
    -1340), (-4640, 6185, -2920), (-580, 3160, 7615)), 4, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0433 : BasePool := (.node gPool6p76_pool76_part_0431
    gPool6p76_pool76_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0434 : BasePool := (.node gPool6p76_pool76_part_0430
    gPool6p76_pool76_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0435 : BasePool := (.leaf ⟨((-545, -8240, 340), (-3616,
    545,
    7412), (-7412, 340, -3641)), 1, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0436 : BasePool := (.leaf ⟨((-7225,
    3140, -2500), (1436, -2785, -7648), (-3748, -7120, 1889)), 1, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0437 : BasePool := (.node gPool6p76_pool76_part_0435
    gPool6p76_pool76_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0438 : BasePool := (.leaf ⟨((5945, -140, 5740), (-5684,
    1025, 5912), (-812, -8200, 641)), 4, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0439 : BasePool := (.leaf ⟨((127,
    20, 8264), (-2540, 7865, 20), (-7864, -2540, 127)), 4, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0440 : BasePool := (.node gPool6p76_pool76_part_0438
    gPool6p76_pool76_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0441 : BasePool := (.node gPool6p76_pool76_part_0437
    gPool6p76_pool76_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0442 : BasePool := (.node gPool6p76_pool76_part_0434
    gPool6p76_pool76_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0443 : BasePool := (.node gPool6p76_pool76_part_0427
    gPool6p76_pool76_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0444 : BasePool := (.node gPool6p76_pool76_part_0412
    gPool6p76_pool76_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0445 : BasePool := (.leaf ⟨((-4365, 3006, 6342), (5970,
    5517, 1494), (-3690, 5370, -5085)), 0, 6,
    11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0446 : BasePool := (.leaf ⟨((5897, 3080, 4904), (3640,
    -7415, 280), (4504, 1960, -6647)), 1, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0447 : BasePool := (.node gPool6p76_pool76_part_0445
    gPool6p76_pool76_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0448 : BasePool := (.leaf ⟨((1985, -3620, 7160), (7972,
    1721, -1340), (-904, 7228, 3905)), 3, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0449 : BasePool := (.leaf ⟨((-3935, 2720, 6740), (-7120,
    97,
    -4196), (-1460, -7804, 2297)), 4, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0450 : BasePool := (.node gPool6p76_pool76_part_0448
    gPool6p76_pool76_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0451 : BasePool := (.node gPool6p76_pool76_part_0447
    gPool6p76_pool76_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0452 : BasePool := (.leaf ⟨((4417, 6680, -2044), (-5960,
    4865, 3020), (3644, -140, 7417)), 4, 2,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0453 : BasePool := (.leaf ⟨((3385, 1340, -7420), (-6044,
    5345, -1792), (4508, 6160, 3169)), 4, 2, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0454 : BasePool := (.node gPool6p76_pool76_part_0452
    gPool6p76_pool76_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0455 : BasePool := (.leaf ⟨((-6049, 5632, -20), (-2320,
    -2465, 7540), (5132, 5524, 3385)), 4, 4, 20,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0456 : BasePool := (.leaf ⟨((-1985, -7780, 1960), (-868,
    -1799, -8020), (7976, -2132, -385)), 3, 1, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0457 : BasePool := (.node gPool6p76_pool76_part_0455
    gPool6p76_pool76_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0458 : BasePool := (.node gPool6p76_pool76_part_0454
    gPool6p76_pool76_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0459 : BasePool := (.node gPool6p76_pool76_part_0451
    gPool6p76_pool76_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0460 : BasePool := (.leaf ⟨((-5033, -6256, -1960), (5744,
    -3017, -5120), (3160,
    -4480, 6185)), 4, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0461 : BasePool := (.leaf ⟨((-5545, 4840, -3760), (-4456,
    -6665, -2008), (-4208,
    680, 7081)), 3, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0462 : BasePool := (.node gPool6p76_pool76_part_0460
    gPool6p76_pool76_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0463 : BasePool := (.leaf ⟨((4295, 3940, -5860), (-5564,
    -2335, -5648),
    (-4348, 6880, 1439)), 3, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0464 : BasePool := (.leaf ⟨((-7511, -2320, -2552), (1552,
    -7735, 2464),
    (-3080, 1760, 7465)), 3, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0465 : BasePool := (.node gPool6p76_pool76_part_0463
    gPool6p76_pool76_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0466 : BasePool := (.node gPool6p76_pool76_part_0462
    gPool6p76_pool76_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0467 : BasePool := (.leaf ⟨((-3871, -7280, -572), (3328,
    -2335, 7196), (-6500, 3140, 4025)), 4, 3, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0468 : BasePool := (.leaf ⟨((-5795, 190, 5890), (-1634,
    7885,
    -1862), (-5662, -2470, -5491)), 1, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0469 : BasePool := (.node gPool6p76_pool76_part_0467
    gPool6p76_pool76_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0470 : BasePool := (.leaf ⟨((3415, 2320, -7160), (2960,
    6815, 3620), (6920, -4060, 1985)), 1, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0471 : BasePool := (.leaf ⟨((7585, 2540, -2080), (3220,
    -4735,
    5960), (640, -6280, -5335)), 4, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0472 : BasePool := (.node gPool6p76_pool76_part_0470
    gPool6p76_pool76_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0473 : BasePool := (.node gPool6p76_pool76_part_0469
    gPool6p76_pool76_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0474 : BasePool := (.node gPool6p76_pool76_part_0466
    gPool6p76_pool76_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0475 : BasePool := (.node gPool6p76_pool76_part_0459
    gPool6p76_pool76_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0476 : BasePool := (.leaf ⟨((5715,
    -4722, -3654), (2610, 6525, -4350), (5370, 1854, 6003)), 0, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0477 : BasePool := (.leaf ⟨((5715, -5886,
    1002), (4830, 5373, 4014), (-3510, -2190, 7155)), 0, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0478 : BasePool := (.node gPool6p76_pool76_part_0476
    gPool6p76_pool76_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0479 : BasePool := (.leaf ⟨((2835, -6510,
    -4230), (1890, -3789, 7098), (-7530, -3402, 189)), 0, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0480 : BasePool := (.leaf ⟨((7265, 1180, 3760),
    (-3940, 2335, 6880), (-80, -7840, 2615)), 4, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0481 : BasePool := (.node gPool6p76_pool76_part_0479
    gPool6p76_pool76_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0482 : BasePool := (.node gPool6p76_pool76_part_0478
    gPool6p76_pool76_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0483 : BasePool := (.leaf ⟨((-7101,
    4050, -1218), (2190, 1485, -7830), (-3618, -7050, -2349)), 0, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0484 : BasePool := (.leaf ⟨((-2873,
    7420, 2236), (5180, 65, 6440), (5764, 3640, -4673)), 1, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0485 : BasePool := (.node gPool6p76_pool76_part_0483
    gPool6p76_pool76_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0486 : BasePool := (.leaf ⟨((7255,
    3760, 1240), (496, 1705, -8072), (-3928, 7160, 1271)), 1, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0487 : BasePool := (.leaf ⟨((2519, 3200,
    -7192), (-7808, 1975, -1856), (1000, 7360, 3625)), 1, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0488 : BasePool := (.node gPool6p76_pool76_part_0486
    gPool6p76_pool76_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0489 : BasePool := (.node gPool6p76_pool76_part_0485
    gPool6p76_pool76_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0490 : BasePool := (.node gPool6p76_pool76_part_0482
    gPool6p76_pool76_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0491 : BasePool := (.leaf ⟨((6985, 3760, 2320), (-1616,
    -1865, 7888), (4112, -7120, -841)), 1, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0492 : BasePool := (.leaf ⟨((4663, 3280, -5984), (4400,
    -6985, -400), (-5216, -2960, -5687)), 1, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0493 : BasePool := (.node gPool6p76_pool76_part_0491
    gPool6p76_pool76_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0494 : BasePool := (.leaf ⟨((7255, -3440, 1960), (-3248,
    -7511, -1160), (2264, 248, -7945)), 1, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0495 : BasePool := (.leaf ⟨((-7105, -4060, 1160), (-1628,
    4729, 6580), (-3896, 5428, -4865)), 1, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0496 : BasePool := (.node gPool6p76_pool76_part_0494
    gPool6p76_pool76_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0497 : BasePool := (.node gPool6p76_pool76_part_0493
    gPool6p76_pool76_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0498 : BasePool := (.leaf ⟨((-7801, -2332, -1420), (580,
    2785, -7760), (2668, -7424, -2465)), 1, 4, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0499 : BasePool := (.leaf ⟨((1985, -7192, -3556), (6920,
    -319, 4508), (-4060, -4060, 5945)), 1, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0500 : BasePool := (.node gPool6p76_pool76_part_0498
    gPool6p76_pool76_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0501 : BasePool := (.leaf ⟨((6535, -4820, 1540), (3020,
    1697, -7504), (4060, 6496, 3103)), 1, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0502 : BasePool := (.leaf ⟨((-1505, 5668, 5824), (-8060,
    -1799, -332), (1040, -5740, 5855)), 1, 5, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0503 : BasePool := (.node gPool6p76_pool76_part_0501
    gPool6p76_pool76_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0504 : BasePool := (.node gPool6p76_pool76_part_0500
    gPool6p76_pool76_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0505 : BasePool := (.node gPool6p76_pool76_part_0497
    gPool6p76_pool76_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0506 : BasePool := (.node gPool6p76_pool76_part_0490
    gPool6p76_pool76_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0507 : BasePool := (.node gPool6p76_pool76_part_0475
    gPool6p76_pool76_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0508 : BasePool := (.node gPool6p76_pool76_part_0444
    gPool6p76_pool76_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0509 : BasePool := (.node gPool6p76_pool76_part_0381
    gPool6p76_pool76_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p76_pool76_part_0510 : BasePool := (.node gPool6p76_pool76_part_0254
    gPool6p76_pool76_part_0509)

/-- Generated certificate root. -/
noncomputable def pool76 : BasePool := gPool6p76_pool76_part_0510

theorem pool76_ok : poolValid 19 29 dirs19 dirs29 pool76 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
