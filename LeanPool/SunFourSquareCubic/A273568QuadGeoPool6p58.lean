/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p58 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool58` for the quad geo pool6p58 case. -/
noncomputable abbrev gPool6p58_pool58Part0000 : BasePool := (.leaf ⟨((-6913, 1960, 4084), (4280,
    385, 7060), (1484, 8020, -1337)), 4, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0001 : BasePool := (.leaf ⟨((-673, -7760, 2764), (-160,
    2785,
    7780), (-8236, 580, -377)), 4, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0002 : BasePool := (.node gPool6p58_pool58Part0000
    gPool6p58_pool58Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0003 : BasePool := (.leaf ⟨((-4703, 4304, -5260), (-6304,
    -5153, 1420), (-2540, 4820, 6215)), 4, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0004 : BasePool := (.leaf ⟨((7481, -308, -3500), (-3500,
    -1375,
    -7360), (-308, 8144, -1375)), 4, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0005 : BasePool := (.node gPool6p58_pool58Part0003
    gPool6p58_pool58Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0006 : BasePool := (.node gPool6p58_pool58Part0002
    gPool6p58_pool58Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0007 : BasePool := (.leaf ⟨((-4025, -3140, -6500),
    (-2564, -6335, 4648), (-6748, 4280, 2111)), 1, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0008 : BasePool := (.leaf ⟨((-2465, 2320, 7540),
    (5792, -4831, 3380), (5356, 6292, -185)), 1, 4, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0009 : BasePool := (.node gPool6p58_pool58Part0007
    gPool6p58_pool58Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0010 : BasePool := (.leaf ⟨((-4735, -2836,
    -6152), (-2540, -6215, 4820), (-6280, 4652, 2689)), 2, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0011 : BasePool := (.leaf ⟨((-1725, 7794,
    -2142), (7650, 867, -3006), (-2610, -2610, -7395)), 0, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0012 : BasePool := (.node gPool6p58_pool58Part0010
    gPool6p58_pool58Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0013 : BasePool := (.node gPool6p58_pool58Part0009
    gPool6p58_pool58Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0014 : BasePool := (.node gPool6p58_pool58Part0006
    gPool6p58_pool58Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0015 : BasePool := (.leaf ⟨((1505, -1040, 8060), (5824,
    5855, -332), (-5668, 5740, 1799)), 3, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0016 : BasePool := (.leaf ⟨((-4295, 7052, 364), (140,
    511,
    -8248), (-7060, -4280, -385)), 3, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0017 : BasePool := (.node gPool6p58_pool58Part0015
    gPool6p58_pool58Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0018 : BasePool := (.leaf ⟨((-3325, 6650, -3610), (1862,
    4541, 6650), (7334, 1862, -3325)), 1, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0019 : BasePool := (.leaf ⟨((1033, 1144, -8120), (56,
    8183,
    1160), (8200, -200, 1015)), 1, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0020 : BasePool := (.node gPool6p58_pool58Part0018
    gPool6p58_pool58Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0021 : BasePool := (.node gPool6p58_pool58Part0017
    gPool6p58_pool58Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0022 : BasePool := (.leaf ⟨((-1193, -200, 8176), (8120,
    -1015, 1160), (976, 8200, 343)), 1, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0023 : BasePool := (.leaf ⟨((-4365, -3270, -6210),
    (-6534,
    4563, 2190), (2562, 6066, -4995)), 0, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0024 : BasePool := (.node gPool6p58_pool58Part0022
    gPool6p58_pool58Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0025 : BasePool := (.leaf ⟨((-6905, 2836, -3548), (-2260,
    3455, 7160), (3940, 6952, -2111)), 1, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0026 : BasePool := (.leaf ⟨((7295, -88, 3884), (440,
    -8191,
    -1012), (3860, 1100, -7225)), 1, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0027 : BasePool := (.node gPool6p58_pool58Part0025
    gPool6p58_pool58Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0028 : BasePool := (.node gPool6p58_pool58Part0024
    gPool6p58_pool58Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0029 : BasePool := (.node gPool6p58_pool58Part0021
    gPool6p58_pool58Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0030 : BasePool := (.node gPool6p58_pool58Part0014
    gPool6p58_pool58Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0031 : BasePool := (.leaf ⟨((-1375, 7636, -2848), (-8140,
    -1145, 860), (400, 2948,
    7711)), 3, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0032 : BasePool := (.leaf ⟨((2345, 3640, -7040), (5576,
    -5975, -1232), (-5632, -4400,
    -4151)), 4, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0033 : BasePool := (.node gPool6p58_pool58Part0031
    gPool6p58_pool58Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0034 : BasePool := (.leaf ⟨((-7105, 3364, 2552), (-4060,
    -6815, -2320), (1160,
    -3248, 7511)), 3, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0035 : BasePool := (.leaf ⟨((2717, -3230, 7106), (-3230,
    -7315, -2090), (7106, -2090,
    -3667)), 3, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0036 : BasePool := (.node gPool6p58_pool58Part0034
    gPool6p58_pool58Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0037 : BasePool := (.node gPool6p58_pool58Part0033
    gPool6p58_pool58Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0038 : BasePool := (.leaf ⟨((-4579, -4978, -4750), (190,
    -5795, 5890),
    (-6878, 3154, 3325)), 1, 4, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0039 : BasePool := (.leaf ⟨((5795, 3154, -4978), (5890,
    -3325, 4750), (-190,
    -6878, -4579)), 3, 5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0040 : BasePool := (.node gPool6p58_pool58Part0038
    gPool6p58_pool58Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0041 : BasePool := (.leaf ⟨((-1235, -190, -8170), (-4750,
    -6707, 874),
    (-6650, 4826, 893)), 4, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0042 : BasePool := (.leaf ⟨((-8225, 640, -500), (-640,
    -1975, 8000), (500,
    8000, 2015)), 1, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0043 : BasePool := (.node gPool6p58_pool58Part0041
    gPool6p58_pool58Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0044 : BasePool := (.node gPool6p58_pool58Part0040
    gPool6p58_pool58Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0045 : BasePool := (.node gPool6p58_pool58Part0037
    gPool6p58_pool58Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0046 : BasePool := (.leaf ⟨((4077, -6930, -1914), (-5214,
    -4365, 4698), (-4950, -1110, -6525)), 0, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0047 : BasePool := (.leaf ⟨((-4995, 4410, -4890), (4614,
    6723, 1350), (4698, -1914, -6525)), 0, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0048 : BasePool := (.node gPool6p58_pool58Part0046
    gPool6p58_pool58Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0049 : BasePool := (.leaf ⟨((2547, -5046, 6030), (-1350,
    -6525, -4890), (7746, 522, -2835)), 0, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0050 : BasePool := (.leaf ⟨((-2695, 6860, 3740), (-1540,
    -4345,
    6860), (7660, 1540, 2695)), 1, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0051 : BasePool := (.node gPool6p58_pool58Part0049
    gPool6p58_pool58Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0052 : BasePool := (.node gPool6p58_pool58Part0048
    gPool6p58_pool58Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0053 : BasePool := (.leaf ⟨((-2465, 7540, 2320), (-7820,
    -2015, -1760), (-1040, -2720, 7735)), 1, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0054 : BasePool := (.leaf ⟨((-6905, 2260, 3940), (4540,
    3655, 5860), (-140, 7060, -4295)), 1, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0055 : BasePool := (.node gPool6p58_pool58Part0053
    gPool6p58_pool58Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0056 : BasePool := (.leaf ⟨((-4255, 4540, -5440),
    (-5060, 2495, 6040), (4960, 6440, 1495)), 3, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0057 : BasePool := (.leaf ⟨((819, 6942, -4410), (-7758,
    -819, -2730), (-2730, 4410, 6435)), 0, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0058 : BasePool := (.node gPool6p58_pool58Part0056
    gPool6p58_pool58Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0059 : BasePool := (.node gPool6p58_pool58Part0055
    gPool6p58_pool58Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0060 : BasePool := (.node gPool6p58_pool58Part0052
    gPool6p58_pool58Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0061 : BasePool := (.node gPool6p58_pool58Part0045
    gPool6p58_pool58Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0062 : BasePool := (.node gPool6p58_pool58Part0030
    gPool6p58_pool58Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0063 : BasePool := (.leaf ⟨((-4131, 1242, -7050), (-7158,
    -819, 4050), (-90, 8130, 1485)), 0, 1, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0064 : BasePool := (.leaf ⟨((3123, -2250, 7314), (186,
    -7875, -2502), (7650, 1110, -2925)), 0, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0065 : BasePool := (.node gPool6p58_pool58Part0063
    gPool6p58_pool58Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0066 : BasePool := (.leaf ⟨((99, 8070, -1782), (-4950,
    1485,
    6450), (6618, 990, 4851)), 0, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0067 : BasePool := (.leaf ⟨((-3555, 1590, -7290), (2106,
    -7533, -2670), (-7158, -3006, 2835)), 0, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0068 : BasePool := (.node gPool6p58_pool58Part0066
    gPool6p58_pool58Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0069 : BasePool := (.node gPool6p58_pool58Part0065
    gPool6p58_pool58Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0070 : BasePool := (.leaf ⟨((6435, -4830, 1890), (-5166,
    -6237, 1650), (462, -2466, -7875)), 0, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0071 : BasePool := (.leaf ⟨((-1985, 3100, -7400), (7900,
    -575, -2360), (-1400, -7640, -2825)), 1, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0072 : BasePool := (.node gPool6p58_pool58Part0070
    gPool6p58_pool58Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0073 : BasePool := (.leaf ⟨((8135, 860, -1180), (-1420,
    6215, -5260), (340, 5380, 6265)), 1, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0074 : BasePool := (.leaf ⟨((2425, -5300, 5860), (7900,
    1735, -1700), (-140, 6100, 5575)), 1, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0075 : BasePool := (.node gPool6p58_pool58Part0073
    gPool6p58_pool58Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0076 : BasePool := (.node gPool6p58_pool58Part0072
    gPool6p58_pool58Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0077 : BasePool := (.node gPool6p58_pool58Part0069
    gPool6p58_pool58Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0078 : BasePool := (.leaf ⟨((-4105, 6440, 3160), (7160,
    3455, 2260), (440, 3860, -7295)), 2,
    0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0079 : BasePool := (.leaf ⟨((99, -6282, 5370), (-7482,
    -2349, -2610), (3510, -4830, -5715)), 0, 4, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0080 : BasePool := (.node gPool6p58_pool58Part0078
    gPool6p58_pool58Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0081 : BasePool := (.leaf ⟨((7965, -2178, -354), (2190,
    7965, 270), (270, -354, 8253)), 0, 5, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0082 : BasePool := (.leaf ⟨((-7875, -2502, -186), (-1110,
    2925, 7650), (-2250, 7314, -3123)), 0, 5, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0083 : BasePool := (.node gPool6p58_pool58Part0081
    gPool6p58_pool58Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0084 : BasePool := (.node gPool6p58_pool58Part0080
    gPool6p58_pool58Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0085 : BasePool := (.leaf ⟨((385, -4280, 7060), (5240,
    -5335, -3520), (6380, 4640, 2465)), 1,
    0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0086 : BasePool := (.leaf ⟨((8109, 162, 1590), (-462,
    8109,
    1530), (-1530, -1590, 7965)), 0, 1, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0087 : BasePool := (.node gPool6p58_pool58Part0085
    gPool6p58_pool58Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0088 : BasePool := (.leaf ⟨((-3555, -2106, -7158), (1590,
    7533, -3006), (7290, -2670, -2835)), 0, 5,
    18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0089 : BasePool := (.leaf ⟨((-4031, 892, -7160), (580,
    -8135, -1340), (-7192, -1156, 3905)), 1, 1, 4,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0090 : BasePool := (.node gPool6p58_pool58Part0088
    gPool6p58_pool58Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0091 : BasePool := (.node gPool6p58_pool58Part0087
    gPool6p58_pool58Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0092 : BasePool := (.node gPool6p58_pool58Part0084
    gPool6p58_pool58Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0093 : BasePool := (.node gPool6p58_pool58Part0077
    gPool6p58_pool58Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0094 : BasePool := (.leaf ⟨((3839, 2552, 6860), (-1960,
    -7105, 3740), (7052,
    -3364, -2695)), 1, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0095 : BasePool := (.leaf ⟨((6649, -1868, 4540), (-4820,
    -3935, 5440), (932, -7024,
    -4255)), 1, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0096 : BasePool := (.node gPool6p58_pool58Part0094
    gPool6p58_pool58Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0097 : BasePool := (.leaf ⟨((7225, 2500, -3140), (2428,
    -7871, -680), (-3196,
    -328, -7615)), 1, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0098 : BasePool := (.leaf ⟨((8063, 1784, -340), (-1816,
    7937, -1420), (20, 1460,
    8135)), 1, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0099 : BasePool := (.node gPool6p58_pool58Part0097
    gPool6p58_pool58Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0100 : BasePool := (.node gPool6p58_pool58Part0096
    gPool6p58_pool58Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0101 : BasePool := (.leaf ⟨((7841, -1312, -2260), (80,
    7265,
    -3940), (2612,
    3716, 6905)), 1, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0102 : BasePool := (.leaf ⟨((-4151, 5632, -4400), (7040,
    2345, -3640), (-1232,
    -5576, -5975)), 1, 1, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0103 : BasePool := (.node gPool6p58_pool58Part0101
    gPool6p58_pool58Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0104 : BasePool := (.leaf ⟨((-2111, -3548, -7160), (3940,
    -6905, 2260),
    (-6952, -2836, 3455)), 1, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0105 : BasePool := (.leaf ⟨((7895, 2360, -640), (1592,
    -3319, 7400), (1856,
    -7192, -3625)), 1, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0106 : BasePool := (.node gPool6p58_pool58Part0104
    gPool6p58_pool58Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0107 : BasePool := (.node gPool6p58_pool58Part0103
    gPool6p58_pool58Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0108 : BasePool := (.node gPool6p58_pool58Part0100
    gPool6p58_pool58Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0109 : BasePool := (.leaf ⟨((-7735, 2720, 1040), (-2912,
    -7241, -2720), (16, -2912, 7735)), 1, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0110 : BasePool := (.leaf ⟨((5641, -5912, 1240), (-6040,
    -5545,
    1040), (88, -1616, -8105)), 1, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0111 : BasePool := (.node gPool6p58_pool58Part0109
    gPool6p58_pool58Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0112 : BasePool := (.leaf ⟨((2689, -7148, 3160), (-7060,
    -3655,
    -2260), (3352, -1964, -7295)), 1, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0113 : BasePool := (.leaf ⟨((5921, -2272, 5300), (3440,
    -4705,
    -5860), (4628, 6404, -2425)), 1, 1, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0114 : BasePool := (.node gPool6p58_pool58Part0112
    gPool6p58_pool58Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0115 : BasePool := (.node gPool6p58_pool58Part0111
    gPool6p58_pool58Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0116 : BasePool := (.leaf ⟨((4985, 5660, 3380),
    (-764, 4705, -6752), (-6548, 3760, 3361)), 1, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0117 : BasePool := (.leaf ⟨((-5369, 2140, 5908), (-1508,
    7105, -3944), (-6100, -3640, -4225)), 1, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0118 : BasePool := (.node gPool6p58_pool58Part0116
    gPool6p58_pool58Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0119 : BasePool := (.leaf ⟨((6497, 1760, 4796),
    (4400, 2015, -6700), (-2596, 7820, 647)), 1, 2, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0120 : BasePool := (.leaf ⟨((55, 640, -8240), (7424,
    -3625, -232), (-3632, -7400, -599)), 1, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0121 : BasePool := (.node gPool6p58_pool58Part0119
    gPool6p58_pool58Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0122 : BasePool := (.node gPool6p58_pool58Part0118
    gPool6p58_pool58Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0123 : BasePool := (.node gPool6p58_pool58Part0115
    gPool6p58_pool58Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0124 : BasePool := (.node gPool6p58_pool58Part0108
    gPool6p58_pool58Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0125 : BasePool := (.node gPool6p58_pool58Part0093
    gPool6p58_pool58Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0126 : BasePool := (.node gPool6p58_pool58Part0062
    gPool6p58_pool58Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0127 : BasePool := (.leaf ⟨((6689, -4780, 848), (-4852,
    -6535, 1436), (-160, -1660, -8095)), 1, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0128 : BasePool := (.leaf ⟨((-6457, 2180, 4676), (-1540,
    6335, -5080), (-4924, -4840, -4543)), 1, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0129 : BasePool := (.node gPool6p58_pool58Part0127
    gPool6p58_pool58Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0130 : BasePool := (.leaf ⟨((3529, -7472, 160), (7120,
    3415,
    2440), (-2272, -904, 7895)), 1, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0131 : BasePool := (.leaf ⟨((3017, -6256, -4480), (5744,
    5033, -3160), (5120, -1960, 6185)), 1, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0132 : BasePool := (.node gPool6p58_pool58Part0130
    gPool6p58_pool58Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0133 : BasePool := (.node gPool6p58_pool58Part0129
    gPool6p58_pool58Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0134 : BasePool := (.leaf ⟨((7415, -280, -3640), (1960,
    -6647, 4504), (-3080, -4904, -5897)), 1, 5,
    1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0135 : BasePool := (.leaf ⟨((65, -5572, 6104), (-5180,
    4729,
    4372), (-6440, -3860, -3455)), 1, 5, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0136 : BasePool := (.node gPool6p58_pool58Part0134
    gPool6p58_pool58Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0137 : BasePool := (.leaf ⟨((-3655, 7412, 116), (-2260,
    -991, -7888), (-7060, -3520, 2465)), 1, 5,
    12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0138 : BasePool := (.leaf ⟨((-1735, 5300, -6100), (-6100,
    3233, 4544), (5300, 5456, 3233)), 1, 5, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0139 : BasePool := (.node gPool6p58_pool58Part0137
    gPool6p58_pool58Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0140 : BasePool := (.node gPool6p58_pool58Part0136
    gPool6p58_pool58Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0141 : BasePool := (.node gPool6p58_pool58Part0133
    gPool6p58_pool58Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0142 : BasePool := (.leaf ⟨((2465, -7888, 116), (-3520,
    -991, 7412), (-7060, -2260,
    -3655)), 1, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0143 : BasePool := (.leaf ⟨((-6985, 4112, 1616), (-2320,
    -841, -7888), (-3760, -7120,
    1865)), 1, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0144 : BasePool := (.node gPool6p58_pool58Part0142
    gPool6p58_pool58Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0145 : BasePool := (.leaf ⟨((5215, 6160, 1780), (-640,
    2783,
    -7756), (-6380, 4756,
    2233)), 1, 5, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0146 : BasePool := (.leaf ⟨((2785, -6320, 4540), (5120,
    -2143, -6124), (5860, 4876, 3193)),
    1, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0147 : BasePool := (.node gPool6p58_pool58Part0145
    gPool6p58_pool58Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0148 : BasePool := (.node gPool6p58_pool58Part0144
    gPool6p58_pool58Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0149 : BasePool := (.leaf ⟨((1985, -4060, 6920), (-7900,
    -2233, 956), (1400,
    -6844, -4417)), 1, 5, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0150 : BasePool := (.leaf ⟨((4553, 3104, 6160), (6496,
    553,
    -5080), (-2320, 7640,
    -2135)), 2, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0151 : BasePool := (.node gPool6p58_pool58Part0149
    gPool6p58_pool58Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0152 : BasePool := (.leaf ⟨((3487, -6884, 2960), (-5884,
    -4537, -3620), (4640,
    -580, -6815)), 2, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0153 : BasePool := (.leaf ⟨((-3361, -3760, -6548),
    (-6752,
    4705, 764), (3380, 5660,
    -4985)), 2, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0154 : BasePool := (.node gPool6p58_pool58Part0152
    gPool6p58_pool58Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0155 : BasePool := (.node gPool6p58_pool58Part0151
    gPool6p58_pool58Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0156 : BasePool := (.node gPool6p58_pool58Part0148
    gPool6p58_pool58Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0157 : BasePool := (.node gPool6p58_pool58Part0141
    gPool6p58_pool58Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0158 : BasePool := (.leaf ⟨((2681, -5740, 5308), (7508,
    3455, -56), (-2180, 4840, 6335)), 2, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0159 : BasePool := (.leaf ⟨((7255, 1960, 3440), (2264,
    -7945,
    -248), (3248, 1160, -7511)), 2, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0160 : BasePool := (.node gPool6p58_pool58Part0158
    gPool6p58_pool58Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0161 : BasePool := (.leaf ⟨((-3415, 2960, -6920), (-4336,
    -6985, -848), (-6152, 3280, 4439)), 2, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0162 : BasePool := (.leaf ⟨((-4985, 4540, -4780), (-6556,
    -2785, 4192), (692, 6320, 5281)), 2, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0163 : BasePool := (.node gPool6p58_pool58Part0161
    gPool6p58_pool58Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0164 : BasePool := (.node gPool6p58_pool58Part0160
    gPool6p58_pool58Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0165 : BasePool := (.leaf ⟨((-6647, 280, 4904),
    (-1960, 7415, -3080), (-4504, -3640, -5897)), 2, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0166 : BasePool := (.leaf ⟨((6689, -160, 4852),
    (848, -8095, -1436), (4780, 1660, -6535)), 2, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0167 : BasePool := (.node gPool6p58_pool58Part0165
    gPool6p58_pool58Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0168 : BasePool := (.leaf ⟨((3319, -7400,
    1592), (-7192, -3625, -1856), (2360, -640, -7895)), 2, 2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0169 : BasePool := (.leaf ⟨((385, 1960,
    -8020), (7976, 1985, 868), (2132, -7780, -1799)), 2, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0170 : BasePool := (.node gPool6p58_pool58Part0168
    gPool6p58_pool58Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0171 : BasePool := (.node gPool6p58_pool58Part0167
    gPool6p58_pool58Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0172 : BasePool := (.node gPool6p58_pool58Part0164
    gPool6p58_pool58Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0173 : BasePool := (.leaf ⟨((673, -3020, 7664), (6100,
    -4985, -2500), (5536, 5860, 1823)), 2, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0174 : BasePool := (.leaf ⟨((7081, -680, 4208), (2008,
    -6665, -4456), (3760, 4840, -5545)), 2, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0175 : BasePool := (.node gPool6p58_pool58Part0173
    gPool6p58_pool58Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0176 : BasePool := (.leaf ⟨((-7673, -2180, -2164), (1340,
    -7615, 2920), (-2764, 2360, 7423)), 2, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0177 : BasePool := (.leaf ⟨((1991, -6580, 4588), (-6412,
    1535, 4984), (-4820, -4760, -4735)), 2, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0178 : BasePool := (.node gPool6p58_pool58Part0176
    gPool6p58_pool58Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0179 : BasePool := (.node gPool6p58_pool58Part0175
    gPool6p58_pool58Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0180 : BasePool := (.leaf ⟨((-7415, 1960, 3080), (-3416,
    -6185, -4288), (1288, -5120, 6359)), 2, 2,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0181 : BasePool := (.leaf ⟨((2519, -7192, -3200), (1000,
    3625, -7360), (7808, 1856, 1975)), 2, 4, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0182 : BasePool := (.node gPool6p58_pool58Part0180
    gPool6p58_pool58Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0183 : BasePool := (.leaf ⟨((6985, 2320, -3760), (4112,
    -841, 7120), (1616, -7888, -1865)), 2, 4, 12,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0184 : BasePool := (.leaf ⟨((3335, -4780, 5860), (-2668,
    5249, 5800), (-7076, -4232, 575)), 2, 4, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0185 : BasePool := (.node gPool6p58_pool58Part0183
    gPool6p58_pool58Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0186 : BasePool := (.node gPool6p58_pool58Part0182
    gPool6p58_pool58Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0187 : BasePool := (.node gPool6p58_pool58Part0179
    gPool6p58_pool58Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0188 : BasePool := (.node gPool6p58_pool58Part0172
    gPool6p58_pool58Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0189 : BasePool := (.node gPool6p58_pool58Part0157
    gPool6p58_pool58Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0190 : BasePool := (.leaf ⟨((6625, 2692, -4144), (-4900,
    2681,
    -6092), (-640, 7340, 3745)), 2, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0191 : BasePool := (.leaf ⟨((-2815, 7160, -3020), (-7640,
    -3137,
    -316), (-1420, 2684, 7687)), 2, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0192 : BasePool := (.node gPool6p58_pool58Part0190
    gPool6p58_pool58Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0193 : BasePool := (.leaf ⟨((-2615, -80, -7840), (-7760,
    1207,
    2576), (1120, 8176, -457)), 2, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0194 : BasePool := (.leaf ⟨((-3655, 1964, -7148), (-2260,
    7295, 3160),
    (7060, 3352, -2689)), 2, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0195 : BasePool := (.node gPool6p58_pool58Part0193
    gPool6p58_pool58Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0196 : BasePool := (.node gPool6p58_pool58Part0192
    gPool6p58_pool58Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0197 : BasePool := (.leaf ⟨((-4535, 640, -6880), (640,
    8233,
    344), (6880, -344, -4567)), 2, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0198 : BasePool := (.leaf ⟨((4225, -2696, 6572), (2360,
    7745, 1660),
    (-6700, 1028, 4729)), 2, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0199 : BasePool := (.node gPool6p58_pool58Part0197
    gPool6p58_pool58Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0200 : BasePool := (.leaf ⟨((3625, -4952, -5536), (-5800,
    1961,
    -5552), (4640, 6320, -2615)), 2, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0201 : BasePool := (.leaf ⟨((4705, -6404, -2272), (-5860,
    -2425,
    -5300), (3440, 4628, -5921)), 2, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0202 : BasePool := (.node gPool6p58_pool58Part0200
    gPool6p58_pool58Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0203 : BasePool := (.node gPool6p58_pool58Part0199
    gPool6p58_pool58Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0204 : BasePool := (.node gPool6p58_pool58Part0196
    gPool6p58_pool58Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0205 : BasePool := (.leaf ⟨((2465, 116,
    7888), (3860, -7225, -1100), (6880, 4012, -2209)), 2, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0206 : BasePool := (.leaf ⟨((5695, 2524, 5432),
    (5660, 185, -6020), (-1960, 7868, -1601)), 2, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0207 : BasePool := (.node gPool6p58_pool58Part0205
    gPool6p58_pool58Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0208 : BasePool := (.leaf ⟨((-7945, -2104,
    -872), (-1160, 1015, 8120), (-1960, 7928, -1271)), 2, 5, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0209 : BasePool := (.leaf ⟨((2593, -5260,
    5824), (-3500, -6265, -4100), (7024, -1180, -4193)), 3, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0210 : BasePool := (.node gPool6p58_pool58Part0208
    gPool6p58_pool58Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0211 : BasePool := (.node gPool6p58_pool58Part0207
    gPool6p58_pool58Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0212 : BasePool := (.leaf ⟨((-6727, 4060, 2564), (-4540,
    -6815, -1120), (1564, -2320, 7777)), 3, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0213 : BasePool := (.leaf ⟨((-3199, 6100, 4568), (3668,
    5575, -4876), (-6680, 140, -4865)), 3, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0214 : BasePool := (.node gPool6p58_pool58Part0212
    gPool6p58_pool58Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0215 : BasePool := (.leaf ⟨((-5761, 5080, -3052), (3448,
    6335, 4036), (4820, 1540, -6535)), 3, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0216 : BasePool := (.leaf ⟨((4537,
    -6700, 1684), (6740, 4735, 680), (-1516, 1000, 8063)), 3, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0217 : BasePool := (.node gPool6p58_pool58Part0215
    gPool6p58_pool58Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0218 : BasePool := (.node gPool6p58_pool58Part0214
    gPool6p58_pool58Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0219 : BasePool := (.node gPool6p58_pool58Part0211
    gPool6p58_pool58Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0220 : BasePool := (.node gPool6p58_pool58Part0204
    gPool6p58_pool58Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0221 : BasePool := (.leaf ⟨((-4025, 3140, -6500), (7196,
    2335, -3328), (572, -7280, -3871)), 3, 3, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0222 : BasePool := (.leaf ⟨((-7673, 2180, 2164), (-1340,
    -7615, 2920), (2764, 2360, 7423)), 3, 3, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0223 : BasePool := (.node gPool6p58_pool58Part0221
    gPool6p58_pool58Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0224 : BasePool := (.leaf ⟨((-7967, 1856, 1180), (1744,
    8033, -860), (-1340, -580, -8135)), 3, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0225 : BasePool := (.leaf ⟨((2695, -7660, 1540), (7732,
    2849, 640), (-1124, 1232, 8095)), 3, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0226 : BasePool := (.node gPool6p58_pool58Part0224
    gPool6p58_pool58Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0227 : BasePool := (.node gPool6p58_pool58Part0223
    gPool6p58_pool58Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0228 : BasePool := (.leaf ⟨((-673, 1264, -8140), (-4736,
    6623, 1420), (6740, 4780, 185)), 3, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0229 : BasePool := (.leaf ⟨((-6391, 1288, -5080), (5240,
    1705, -6160), (88, -7984, -2135)), 3, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0230 : BasePool := (.node gPool6p58_pool58Part0228
    gPool6p58_pool58Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0231 : BasePool := (.leaf ⟨((-3905, 1340, -7160), (7228,
    1721, -3620), (904, -7972, -1985)), 3, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0232 : BasePool := (.leaf ⟨((-7465, -3080, 1760), (2552,
    -7511, -2320), (2464, -1552, 7735)), 3, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0233 : BasePool := (.node gPool6p58_pool58Part0231
    gPool6p58_pool58Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0234 : BasePool := (.node gPool6p58_pool58Part0230
    gPool6p58_pool58Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0235 : BasePool := (.node gPool6p58_pool58Part0227
    gPool6p58_pool58Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0236 : BasePool := (.leaf ⟨((1183, -6844, 4480), (7844,
    2233, 1340), (-2320, 4060, 6815)), 3, 4, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0237 : BasePool := (.leaf ⟨((-1247, 8096, -1100), (-5104,
    97, 6500), (6380, 1660, 4985)), 3, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0238 : BasePool := (.node gPool6p58_pool58Part0236
    gPool6p58_pool58Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0239 : BasePool := (.leaf ⟨((-7753, -896, 2720), (-896,
    -6697, -4760), (2720, -4760, 6185)), 3, 4, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0240 : BasePool := (.leaf ⟨((-2569, 5992, -5080), (3160,
    -4105, -6440), (-7192, -3944, -1015)), 3, 4, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0241 : BasePool := (.node gPool6p58_pool58Part0239
    gPool6p58_pool58Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0242 : BasePool := (.node gPool6p58_pool58Part0238
    gPool6p58_pool58Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0243 : BasePool := (.leaf ⟨((6919, 2708, -3620), (1420,
    -7585, -2960), (-4292, 1856,
    -6815)), 3, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0244 : BasePool := (.leaf ⟨((3497, 5104, 5480), (6896,
    -4553, -160), (2920, 4640,
    -6185)), 3, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0245 : BasePool := (.node gPool6p58_pool58Part0243
    gPool6p58_pool58Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0246 : BasePool := (.leaf ⟨((-5825, 4808, -3356), (5800,
    4031, -4292), (-860,
    -5380, -6215)), 3, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0247 : BasePool := (.leaf ⟨((-4735, 4984, -4588), (-4760,
    1535, 6580), (4820,
    6412, 1991)), 3, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0248 : BasePool := (.node gPool6p58_pool58Part0246
    gPool6p58_pool58Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0249 : BasePool := (.node gPool6p58_pool58Part0245
    gPool6p58_pool58Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0250 : BasePool := (.node gPool6p58_pool58Part0242
    gPool6p58_pool58Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0251 : BasePool := (.node gPool6p58_pool58Part0235
    gPool6p58_pool58Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0252 : BasePool := (.node gPool6p58_pool58Part0220
    gPool6p58_pool58Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0253 : BasePool := (.node gPool6p58_pool58Part0189
    gPool6p58_pool58Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0254 : BasePool := (.node gPool6p58_pool58Part0126
    gPool6p58_pool58Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0255 : BasePool := (.leaf ⟨((7255, -3928, 496), (-1240,
    -1271, 8072), (-3760, -7160, -1705)), 3, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0256 : BasePool := (.leaf ⟨((223, -2836, 7760), (-6836,
    -4423, -1420), (4640, -6380, -2465)), 4, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0257 : BasePool := (.node gPool6p58_pool58Part0255
    gPool6p58_pool58Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0258 : BasePool := (.leaf ⟨((1633, -3556, 7280), (2044,
    7367, 3140), (-7840, 1180, 2335)), 4, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0259 : BasePool := (.leaf ⟨((-991, 6412, -5120), (6100,
    4025, 3860), (5488, -3316, -5215)), 4, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0260 : BasePool := (.node gPool6p58_pool58Part0258
    gPool6p58_pool58Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0261 : BasePool := (.node gPool6p58_pool58Part0257
    gPool6p58_pool58Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0262 : BasePool := (.leaf ⟨((4991, 2488, 6100), (6440,
    -3455, -3860), (1388, 7084, -4025)), 4, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0263 : BasePool := (.leaf ⟨((-3913, 16, -7280), (6416,
    3913,
    -3440), (3440, -7280, -1865)), 4, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0264 : BasePool := (.node gPool6p58_pool58Part0262
    gPool6p58_pool58Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0265 : BasePool := (.leaf ⟨((-5641, -5288, 2920), (-5800,
    3625, -4640), (1688, -5216, -6185)), 4, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0266 : BasePool := (.leaf ⟨((-7969, -2192, -20), (-2080,
    7585, -2540), (692, -2444, -7865)), 4, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0267 : BasePool := (.node gPool6p58_pool58Part0265
    gPool6p58_pool58Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0268 : BasePool := (.node gPool6p58_pool58Part0264
    gPool6p58_pool58Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0269 : BasePool := (.node gPool6p58_pool58Part0261
    gPool6p58_pool58Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0270 : BasePool := (.leaf ⟨((-5345, 1340, -6160), (-28,
    8071, 1780), (6304, 1172, -5215)),
    4, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0271 : BasePool := (.leaf ⟨((5063, -5516, -3500), (5684,
    1537, 5800), (-3220, -5960, 4735)), 4, 1,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0272 : BasePool := (.node gPool6p58_pool58Part0270
    gPool6p58_pool58Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0273 : BasePool := (.leaf ⟨((8183, 1144, -200), (56,
    1033,
    8200), (1160, -8120, 1015)), 4, 1, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0274 : BasePool := (.leaf ⟨((2825, -7640, -1400), (4504,
    2825, -6328), (6328, 1400, 5129)), 4, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0275 : BasePool := (.node gPool6p58_pool58Part0273
    gPool6p58_pool58Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0276 : BasePool := (.node gPool6p58_pool58Part0272
    gPool6p58_pool58Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0277 : BasePool := (.leaf ⟨((4193, 1180, 7024), (4100,
    6265,
    -3500), (-5824, 5260, 2593)), 4, 2, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0278 : BasePool := (.leaf ⟨((7105, 1160, -4060), (1816,
    6335, 4988), (3812, -5180, 5191)), 4, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0279 : BasePool := (.node gPool6p58_pool58Part0277
    gPool6p58_pool58Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0280 : BasePool := (.leaf ⟨((2687, -20, 7816), (4780,
    -6535,
    -1660), (6184, 5060, -2113)), 4, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0281 : BasePool := (.leaf ⟨((-7879, 580, 2428), (-1828,
    -6815, -4304), (1700, -4640, 6625)), 4, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0282 : BasePool := (.node gPool6p58_pool58Part0280
    gPool6p58_pool58Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0283 : BasePool := (.node gPool6p58_pool58Part0279
    gPool6p58_pool58Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0284 : BasePool := (.node gPool6p58_pool58Part0276
    gPool6p58_pool58Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0285 : BasePool := (.node gPool6p58_pool58Part0269
    gPool6p58_pool58Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0286 : BasePool := (.leaf ⟨((-3839, 5480, -4852), (5048,
    -1985, -6236), (-5300,
    -5860, -2425)), 4, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0287 : BasePool := (.leaf ⟨((3071, -140, 7672), (-4172,
    6905, 1796), (-6440, -4540,
    2495)), 4, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0288 : BasePool := (.node gPool6p58_pool58Part0286
    gPool6p58_pool58Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0289 : BasePool := (.leaf ⟨((-5825, 860, -5800), (3676,
    6905, -2668), (4568, -4460,
    -5249)), 4, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0290 : BasePool := (.leaf ⟨((-7777, 1120, -2564), (-2320,
    -6815, 4060), (-1564, 4540,
    6727)), 4, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0291 : BasePool := (.node gPool6p58_pool58Part0289
    gPool6p58_pool58Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0292 : BasePool := (.node gPool6p58_pool58Part0288
    gPool6p58_pool58Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0293 : BasePool := (.leaf ⟨((7265, 3760, 1180), (3104,
    -3935, -6572),
    (-2428, 6220, -4871)), 4, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0294 : BasePool := (.leaf ⟨((-2689, 7060, 3352), (-7148,
    -3655, 1964),
    (3160, -2260, 7295)), 4, 3, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0295 : BasePool := (.node gPool6p58_pool58Part0293
    gPool6p58_pool58Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0296 : BasePool := (.leaf ⟨((3625, -640, 7400), (7424,
    55,
    -3632),
    (232, 8240, 599)), 4, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0297 : BasePool := (.leaf ⟨((-4183, 5800, 4144), (-6440,
    -1015, -5080), (-3056,
    -5800, 5033)), 4, 3, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0298 : BasePool := (.node gPool6p58_pool58Part0296
    gPool6p58_pool58Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0299 : BasePool := (.node gPool6p58_pool58Part0295
    gPool6p58_pool58Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0300 : BasePool := (.node gPool6p58_pool58Part0292
    gPool6p58_pool58Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0301 : BasePool := (.leaf ⟨((2975, -2300, 7360), (7268,
    -1799, -3500), (2576, 7732, 1375)), 4, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0302 : BasePool := (.leaf ⟨((7105, 2552, -3364), (-3640,
    7039,
    -2348), (2140, 3500, 7175)), 4, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0303 : BasePool := (.node gPool6p58_pool58Part0301
    gPool6p58_pool58Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0304 : BasePool := (.leaf ⟨((7465, 2552, -2464), (-3080,
    7511,
    -1552), (1760, 2320, 7735)), 4, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0305 : BasePool := (.leaf ⟨((-5695, 1828, 5704), (-5860,
    -71, -5828),
    (-1240, -8060, 1345)), 4, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0306 : BasePool := (.node gPool6p58_pool58Part0304
    gPool6p58_pool58Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0307 : BasePool := (.node gPool6p58_pool58Part0303
    gPool6p58_pool58Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0308 : BasePool := (.leaf ⟨((3265, 1700, 7400), (7580,
    -263, -3284), (-440, 8084, -1663)), 4, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0309 : BasePool := (.leaf ⟨((1975, -6016, 5312), (640,
    -5335,
    -6280), (8000, 1912, -809)), 4, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0310 : BasePool := (.node gPool6p58_pool58Part0308
    gPool6p58_pool58Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0311 : BasePool := (.leaf ⟨((7615, -3160, -580), (-680,
    -127,
    -8236), (3140, 7636, -377)), 4, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0312 : BasePool := (.leaf ⟨((575, -6044, 5608), (5860,
    -3655, -4540),
    (5800, 4292, 4031)), 4, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0313 : BasePool := (.node gPool6p58_pool58Part0311
    gPool6p58_pool58Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0314 : BasePool := (.node gPool6p58_pool58Part0310
    gPool6p58_pool58Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0315 : BasePool := (.node gPool6p58_pool58Part0307
    gPool6p58_pool58Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0316 : BasePool := (.node gPool6p58_pool58Part0300
    gPool6p58_pool58Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0317 : BasePool := (.node gPool6p58_pool58Part0285
    gPool6p58_pool58Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0318 : BasePool := (.leaf ⟨((-2495,
    1796, -7672), (-4540, -6905, -140), (-6440, 4172, 3071)), 4, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0319 : BasePool := (.leaf ⟨((4031,
    -4292, 5800), (580, 6815, 4640), (-7192, -1856, 3625)), 4, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0320 : BasePool := (.node gPool6p58_pool58Part0318
    gPool6p58_pool58Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0321 : BasePool := (.leaf ⟨((-1537,
    -3016, -7540), (-3016, 7337, -2320), (7540, 2320, -2465)), 1, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0322 : BasePool := (.leaf ⟨((-6973,
    3686, -2470), (3914, 7277, -190), (2090, -1330, -7885)), 1, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0323 : BasePool := (.node gPool6p58_pool58Part0321
    gPool6p58_pool58Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0324 : BasePool := (.node gPool6p58_pool58Part0320
    gPool6p58_pool58Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0325 : BasePool := (.leaf ⟨((893, 874, 8170), (4826,
    -6707,
    190), (6650, 4750, -1235)), 4, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0326 : BasePool := (.leaf ⟨((3059,
    -7562, -1330), (6650, 3325, -3610), (3838, 266, 7315)), 3, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0327 : BasePool := (.node gPool6p58_pool58Part0325
    gPool6p58_pool58Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0328 : BasePool := (.leaf ⟨((3325,
    5890, -4750), (3154, -5795, -4978), (-6878, 190, -4579)), 2, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0329 : BasePool := (.leaf ⟨((-893, -6650,
    4826), (-8170, 1235, 190), (-874, -4750, -6707)), 2, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0330 : BasePool := (.node gPool6p58_pool58Part0328
    gPool6p58_pool58Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0331 : BasePool := (.node gPool6p58_pool58Part0327
    gPool6p58_pool58Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0332 : BasePool := (.node gPool6p58_pool58Part0324
    gPool6p58_pool58Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0333 : BasePool := (.leaf ⟨((-3555, 7158, -2106), (7290,
    2835, -2670), (-1590, -3006, -7533)), 0, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0334 : BasePool := (.leaf ⟨((385, 4280, -7060), (-5240,
    -5335, -3520), (-6380, 4640, 2465)), 4, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0335 : BasePool := (.node gPool6p58_pool58Part0333
    gPool6p58_pool58Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0336 : BasePool := (.leaf ⟨((45, 1110, -8190), (-7722,
    2925,
    354), (2946, 7650, 1053)), 0, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0337 : BasePool := (.leaf ⟨((1985, 5480, 5860), (-1960,
    6185, -5120), (-7780, -160, 2785)), 2, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0338 : BasePool := (.node gPool6p58_pool58Part0336
    gPool6p58_pool58Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0339 : BasePool := (.node gPool6p58_pool58Part0335
    gPool6p58_pool58Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0340 : BasePool := (.leaf ⟨((-4985, 4780, -4540), (5660,
    185, -6020), (-3380, -6740, -3385)), 2, 0, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0341 : BasePool := (.leaf ⟨((-2815, -7160, -3020),
    (-5720,
    -265, 5960), (-5260, 4120, -4865)), 4, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0342 : BasePool := (.node gPool6p58_pool58Part0340
    gPool6p58_pool58Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0343 : BasePool := (.leaf ⟨((-6265, 5260, 1180), (5380,
    6215, 860), (-340, 1420, -8135)), 4, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0344 : BasePool := (.leaf ⟨((7587, -234, 3270), (-3210,
    -2205, 7290), (666, -7962, -2115)), 0, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0345 : BasePool := (.node gPool6p58_pool58Part0343
    gPool6p58_pool58Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0346 : BasePool := (.node gPool6p58_pool58Part0342
    gPool6p58_pool58Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0347 : BasePool := (.node gPool6p58_pool58Part0339
    gPool6p58_pool58Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0348 : BasePool := (.node gPool6p58_pool58Part0332
    gPool6p58_pool58Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0349 : BasePool := (.leaf ⟨((-189, 7098, -4230), (3402,
    -3789, -6510), (-7530, -1890,
    -2835)), 0, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0350 : BasePool := (.leaf ⟨((-1485, 2190, -7830), (-7902,
    1485, 1914), (1914, 7830,
    1827)), 0, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0351 : BasePool := (.node gPool6p58_pool58Part0349
    gPool6p58_pool58Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0352 : BasePool := (.leaf ⟨((-99, 8070, 1782), (4950,
    1485,
    -6450), (-6618, 990,
    -4851)), 0, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0353 : BasePool := (.leaf ⟨((-6435, -4410, -2730),
    (-2730,
    -819, 7758), (-4410, 6942,
    -819)), 0, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0354 : BasePool := (.node gPool6p58_pool58Part0352
    gPool6p58_pool58Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0355 : BasePool := (.node gPool6p58_pool58Part0351
    gPool6p58_pool58Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0356 : BasePool := (.leaf ⟨((6199, 4432, -3200), (-3760,
    -55, -7360),
    (-3968, 6976, 1975)), 1, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0357 : BasePool := (.leaf ⟨((-4001, 7120, -1268), (-7232,
    -3935, 724), (20,
    1460, 8135)), 1, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0358 : BasePool := (.node gPool6p58_pool58Part0356
    gPool6p58_pool58Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0359 : BasePool := (.leaf ⟨((-5215, 4340, -4720), (-5996,
    -1145, 5572),
    (2272, 6940, 3871)), 1, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0360 : BasePool := (.leaf ⟨((-4423, 500, -6964), (6700,
    -2015, -4400),
    (-1964, -8000, 673)), 1, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0361 : BasePool := (.node gPool6p58_pool58Part0359
    gPool6p58_pool58Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0362 : BasePool := (.node gPool6p58_pool58Part0358
    gPool6p58_pool58Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0363 : BasePool := (.node gPool6p58_pool58Part0355
    gPool6p58_pool58Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0364 : BasePool := (.leaf ⟨((-2807, -6680, 3976),
    (-5800, -1015, -5800), (5176, -4760, -4343)), 1, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0365 : BasePool := (.leaf ⟨((5695, 1240, 5860),
    (-3352, 7361, 1700), (-4964, -3548, 5575)), 1, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0366 : BasePool := (.node gPool6p58_pool58Part0364
    gPool6p58_pool58Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0367 : BasePool := (.leaf ⟨((8105, -88, 1616),
    (1240, 5641, -5912), (-1040, 6040, 5545)), 1, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0368 : BasePool := (.leaf ⟨((-809, -5312, -6280),
    (8000, -1975, 640), (-1912, -6016, 5335)), 2, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0369 : BasePool := (.node gPool6p58_pool58Part0367
    gPool6p58_pool58Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0370 : BasePool := (.node gPool6p58_pool58Part0366
    gPool6p58_pool58Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0371 : BasePool := (.leaf ⟨((-673, -2764,
    -7760), (-8236, 377, 580), (160, 7780, -2785)), 2, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0372 : BasePool := (.leaf ⟨((-7967, -1856, -1180),
    (-1744, 8033, -860), (1340, -580, -8135)), 2, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0373 : BasePool := (.node gPool6p58_pool58Part0371
    gPool6p58_pool58Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0374 : BasePool := (.leaf ⟨((8225, 800, -140),
    (-368, 2401, -7900), (-724, 7868, 2425)), 2, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0375 : BasePool := (.leaf ⟨((4417, -6920, 956), (1400,
    1985, 7900), (-6844, -4060, 2233)), 2, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0376 : BasePool := (.node gPool6p58_pool58Part0374
    gPool6p58_pool58Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0377 : BasePool := (.node gPool6p58_pool58Part0373
    gPool6p58_pool58Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0378 : BasePool := (.node gPool6p58_pool58Part0370
    gPool6p58_pool58Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0379 : BasePool := (.node gPool6p58_pool58Part0363
    gPool6p58_pool58Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0380 : BasePool := (.node gPool6p58_pool58Part0348
    gPool6p58_pool58Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0381 : BasePool := (.node gPool6p58_pool58Part0317
    gPool6p58_pool58Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0382 : BasePool := (.leaf ⟨((-6815, 4060, -2320), (-4540,
    -6727, 1564), (-1120, 2564, 7777)), 2, 5, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0383 : BasePool := (.leaf ⟨((647, 6700, 4796), (7820,
    -2015,
    1760), (2596, 4400, -6497)), 3, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0384 : BasePool := (.node gPool6p58_pool58Part0382
    gPool6p58_pool58Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0385 : BasePool := (.leaf ⟨((-7465, -440, -3520), (-3256,
    4105, 6392), (1408, 7160, -3881)), 3, 2, 18,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0386 : BasePool := (.leaf ⟨((-2887, -5684, -5260), (4084,
    -5887, 4120), (-6580, -1160, 4865)), 3, 4, 11,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0387 : BasePool := (.node gPool6p58_pool58Part0385
    gPool6p58_pool58Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0388 : BasePool := (.node gPool6p58_pool58Part0384
    gPool6p58_pool58Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0389 : BasePool := (.leaf ⟨((8183, -1160, -56), (200,
    1015,
    8200), (-1144, -8120, 1033)), 4,
    2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0390 : BasePool := (.leaf ⟨((-2143, -6320, 4876), (-5120,
    -2785, -5860), (6124, -4540, -3193)), 4, 2,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0391 : BasePool := (.node gPool6p58_pool58Part0389
    gPool6p58_pool58Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0392 : BasePool := (.leaf ⟨((-641, -5740, 5912), (812,
    -5945, -5684), (8200, 140, 1025)), 4, 2,
    19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0393 : BasePool := (.leaf ⟨((-7967, -1180, 1856), (-1340,
    8135, -580), (-1744, -860, -8033)), 4, 3, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0394 : BasePool := (.node gPool6p58_pool58Part0392
    gPool6p58_pool58Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0395 : BasePool := (.node gPool6p58_pool58Part0391
    gPool6p58_pool58Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0396 : BasePool := (.node gPool6p58_pool58Part0388
    gPool6p58_pool58Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0397 : BasePool := (.leaf ⟨((1375, 4640, -6700), (1616,
    -6815, -4388), (-7988, -580,
    -2041)), 4, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0398 : BasePool := (.leaf ⟨((647, -4796, 6700), (2596,
    6497,
    4400), (-7820, 1760, 2015)),
    4, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0399 : BasePool := (.node gPool6p58_pool58Part0397
    gPool6p58_pool58Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0400 : BasePool := (.leaf ⟨((1235, -6650, -4750), (-8170,
    -893, -874), (190, 4826,
    -6707)), 3, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0401 : BasePool := (.leaf ⟨((3385, 20, -7540), (1340,
    -8135,
    580), (-7420, -1460, -3335)),
    4, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0402 : BasePool := (.node gPool6p58_pool58Part0400
    gPool6p58_pool58Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0403 : BasePool := (.node gPool6p58_pool58Part0399
    gPool6p58_pool58Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0404 : BasePool := (.leaf ⟨((-3555, -1590, 7290), (-2106,
    -7533, -2670), (7158,
    -3006, 2835)), 0, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0405 : BasePool := (.leaf ⟨((-6045, -1422, 5454), (-5310,
    -1245, -6210), (1890,
    -8046, -3)), 0, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0406 : BasePool := (.node gPool6p58_pool58Part0404
    gPool6p58_pool58Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0407 : BasePool := (.leaf ⟨((-4705, 5860, -3440), (5660,
    5695, 1960), (3760,
    -1240, -7255)), 4, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0408 : BasePool := (.leaf ⟨((3555, -2610, -6990), (7290,
    -435, 3870), (-1590,
    -7830, 2115)), 0, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0409 : BasePool := (.node gPool6p58_pool58Part0407
    gPool6p58_pool58Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0410 : BasePool := (.node gPool6p58_pool58Part0406
    gPool6p58_pool58Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0411 : BasePool := (.node gPool6p58_pool58Part0403
    gPool6p58_pool58Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0412 : BasePool := (.node gPool6p58_pool58Part0396
    gPool6p58_pool58Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0413 : BasePool := (.leaf ⟨((-647, -7820, -2596),
    (6700, -2015, 4400), (-4796, -1760, 6497)), 2, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0414 : BasePool := (.leaf ⟨((5281, -5708, -2800),
    (-6100, -5575, -140), (-1792, 2156, -7775)), 2, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0415 : BasePool := (.node gPool6p58_pool58Part0413
    gPool6p58_pool58Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0416 : BasePool := (.leaf ⟨((-185, -7540,
    -3380), (5356, 2465, -5792), (6292, -2320, 4831)), 3, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0417 : BasePool := (.leaf ⟨((-185, 7868, 2524),
    (6020, -1601, 5432), (5660, 1960, -5695)), 3, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0418 : BasePool := (.node gPool6p58_pool58Part0416
    gPool6p58_pool58Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0419 : BasePool := (.node gPool6p58_pool58Part0415
    gPool6p58_pool58Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0420 : BasePool := (.leaf ⟨((-7255,
    3760, 1240), (3632, 7351, -1040), (-1576, -368, -8105)), 4, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0421 : BasePool := (.leaf ⟨((-5687, 5216,
    2960), (5984, 4663, 3280), (400, 4400, -6985)), 4, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0422 : BasePool := (.node gPool6p58_pool58Part0420
    gPool6p58_pool58Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0423 : BasePool := (.leaf ⟨((3405, -7290,
    -1890), (-6966, -3837, 2250), (-2862, 666, -7725)), 0, 4, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0424 : BasePool := (.leaf ⟨((6847, -3896,
    2500), (-904, -5503, -6100), (4540, 4780, -4985)), 1, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0425 : BasePool := (.node gPool6p58_pool58Part0423
    gPool6p58_pool58Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0426 : BasePool := (.node gPool6p58_pool58Part0422
    gPool6p58_pool58Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0427 : BasePool := (.node gPool6p58_pool58Part0419
    gPool6p58_pool58Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0428 : BasePool := (.leaf ⟨((-4985, -5660, -3380), (6500,
    -4927, -1336), (-1100, -3464, 7423)), 1, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0429 : BasePool := (.leaf ⟨((1501, -7790, 2318), (-8018,
    -1805, -874), (1330, -2090, -7885)), 2, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0430 : BasePool := (.node gPool6p58_pool58Part0428
    gPool6p58_pool58Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0431 : BasePool := (.leaf ⟨((2345, -3640, 7040), (6968,
    -2551, -3640), (3776, 6968, 2345)), 1, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0432 : BasePool := (.leaf ⟨((-3169, -1792, -7420),
    (-6160,
    5345, 1340), (4508, 6044, -3385)), 1, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0433 : BasePool := (.node gPool6p58_pool58Part0431
    gPool6p58_pool58Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0434 : BasePool := (.node gPool6p58_pool58Part0430
    gPool6p58_pool58Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0435 : BasePool := (.leaf ⟨((5129, -6328, -1400), (1400,
    2825, -7640), (6328, 4504, 2825)), 2, 1,
    1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0436 : BasePool := (.leaf ⟨((1289, -7048, 4120), (440,
    -4105, -7160), (8152, 1336, -265)), 2, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0437 : BasePool := (.node gPool6p58_pool58Part0435
    gPool6p58_pool58Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0438 : BasePool := (.leaf ⟨((-7225, -3884, -1012),
    (-3860,
    7295, -440), (1100, 88, -8191)), 3, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0439 : BasePool := (.leaf ⟨((-8095, -1232, 1124), (-640,
    -2849, -7732), (1540, -7660, 2695)), 3, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0440 : BasePool := (.node gPool6p58_pool58Part0438
    gPool6p58_pool58Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0441 : BasePool := (.node gPool6p58_pool58Part0437
    gPool6p58_pool58Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0442 : BasePool := (.node gPool6p58_pool58Part0434
    gPool6p58_pool58Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0443 : BasePool := (.node gPool6p58_pool58Part0427
    gPool6p58_pool58Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0444 : BasePool := (.node gPool6p58_pool58Part0412
    gPool6p58_pool58Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0445 : BasePool := (.leaf ⟨((1501, 7790, -2318), (8018,
    -1805, -874), (-1330,
    -2090, -7885)), 3, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0446 : BasePool := (.leaf ⟨((5715, -2730, 5310), (4830,
    6435, -1890), (-3510, 4410,
    6045)), 0, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0447 : BasePool := (.node gPool6p58_pool58Part0445
    gPool6p58_pool58Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0448 : BasePool := (.leaf ⟨((-435, 3870, -7290), (-7830,
    2115, 1590), (2610, 6990,
    3555)), 0, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0449 : BasePool := (.leaf ⟨((-385, 8020, 1960), (7660,
    -385,
    3080), (3080, 1960, -7415)),
    4, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0450 : BasePool := (.node gPool6p58_pool58Part0448
    gPool6p58_pool58Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0451 : BasePool := (.node gPool6p58_pool58Part0447
    gPool6p58_pool58Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0452 : BasePool := (.leaf ⟨((265, -8200, -1000), (-1000,
    -1025, 8140), (-8200,
    -140, -1025)), 4, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0453 : BasePool := (.leaf ⟨((5335, -640, -6280), (2080,
    -7585, 2540), (-5960,
    -3220, -4735)), 4, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0454 : BasePool := (.node gPool6p58_pool58Part0452
    gPool6p58_pool58Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0455 : BasePool := (.leaf ⟨((-2465, -6380, 4640), (-7060,
    -385, -4280),
    (3520, -5240, -5335)), 2, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0456 : BasePool := (.leaf ⟨((-2815, -7160, 3020), (-5720,
    -265, -5960),
    (5260, -4120, -4865)), 3, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0457 : BasePool := (.node gPool6p58_pool58Part0455
    gPool6p58_pool58Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0458 : BasePool := (.node gPool6p58_pool58Part0454
    gPool6p58_pool58Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0459 : BasePool := (.node gPool6p58_pool58Part0451
    gPool6p58_pool58Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0460 : BasePool := (.leaf ⟨((3837, 6966, -2250),
    (7290, -3405, 1890), (666, -2862, -7725)), 0, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0461 : BasePool := (.leaf ⟨((99, -6618, 4950), (1782,
    4851, 6450), (-8070, 990, 1485)), 0, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0462 : BasePool := (.node gPool6p58_pool58Part0460
    gPool6p58_pool58Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0463 : BasePool := (.leaf ⟨((3405, 7290, 1890), (6966,
    -3837, 2250), (2862, 666, -7725)), 0, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0464 : BasePool := (.leaf ⟨((6237, 5166, -1650), (4830,
    -6435,
    -1890), (-2466, 462, -7875)), 0, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0465 : BasePool := (.node gPool6p58_pool58Part0463
    gPool6p58_pool58Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0466 : BasePool := (.node gPool6p58_pool58Part0462
    gPool6p58_pool58Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0467 : BasePool := (.leaf ⟨((6003, -5670, -354),
    (5046, 5085, 4122), (-2610, -3210, 7155)), 0, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0468 : BasePool := (.leaf ⟨((-4749, 2682, 6210),
    (-5418, -6051, -1530), (4050, -4950, 5235)), 0, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0469 : BasePool := (.node gPool6p58_pool58Part0467
    gPool6p58_pool58Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0470 : BasePool := (.leaf ⟨((-6401, 5032,
    -1420), (1000, -1025, -8140), (-5132, -6476, 185)), 2, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0471 : BasePool := (.leaf ⟨((-769, -8200,
    -692), (-1208, -575, 8156), (-8140, 860, -1145)), 2, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0472 : BasePool := (.node gPool6p58_pool58Part0470
    gPool6p58_pool58Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0473 : BasePool := (.node gPool6p58_pool58Part0469
    gPool6p58_pool58Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0474 : BasePool := (.node gPool6p58_pool58Part0466
    gPool6p58_pool58Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0475 : BasePool := (.node gPool6p58_pool58Part0459
    gPool6p58_pool58Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0476 : BasePool := (.leaf ⟨((6329, 1628, -5060), (5060,
    -4255, 4960), (-1628, -6896, -4255)), 2, 4, 12,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0477 : BasePool := (.leaf ⟨((6649, -4540, -1868), (932,
    4255, -7024), (4820, 5440, 3935)), 3, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0478 : BasePool := (.node gPool6p58_pool58Part0476
    gPool6p58_pool58Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0479 : BasePool := (.leaf ⟨((-3905, 1340, -7160), (-1156,
    -8135, -892), (-7192, 580, 4031)), 3, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0480 : BasePool := (.leaf ⟨((-7721, -1120, 2728), (2272,
    2615, 7504), (-1880, 7760, -2135)), 3, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0481 : BasePool := (.node gPool6p58_pool58Part0479
    gPool6p58_pool58Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0482 : BasePool := (.node gPool6p58_pool58Part0478
    gPool6p58_pool58Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0483 : BasePool := (.leaf ⟨((185, -6476, 5132), (8140,
    1025,
    1000), (-1420, 5032, 6401)), 3, 5, 20,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0484 : BasePool := (.leaf ⟨((3745, -340, -7360), (-3892,
    6919, -2300), (6256, 4508, 2975)), 4, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0485 : BasePool := (.node gPool6p58_pool58Part0483
    gPool6p58_pool58Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0486 : BasePool := (.leaf ⟨((-5503, 6100, 904), (-4780,
    -4985, 4540), (3896, 2500, 6847)), 4, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0487 : BasePool := (.leaf ⟨((6985, -400, 4400), (2960,
    -5687, -5216), (3280, 5984, -4663)), 4, 5, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0488 : BasePool := (.node gPool6p58_pool58Part0486
    gPool6p58_pool58Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0489 : BasePool := (.node gPool6p58_pool58Part0485
    gPool6p58_pool58Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0490 : BasePool := (.node gPool6p58_pool58Part0482
    gPool6p58_pool58Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0491 : BasePool := (.leaf ⟨((2695, 1540, -7660), (6860,
    -4345, 1540), (-3740, -6860,
    -2695)), 2, 0, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0492 : BasePool := (.leaf ⟨((1025, 8140, 1000), (-6476,
    185,
    5132), (5032, -1420, 6401)),
    4, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0493 : BasePool := (.node gPool6p58_pool58Part0491
    gPool6p58_pool58Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0494 : BasePool := (.leaf ⟨((-7295, 3860, -440), (2260,
    3455, -7160), (-3160, -6440,
    -4105)), 3, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0495 : BasePool := (.leaf ⟨((5215, -6380, -640), (-6412,
    -5191, -500), (-16, 812,
    -8225)), 2, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0496 : BasePool := (.node gPool6p58_pool58Part0494
    gPool6p58_pool58Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0497 : BasePool := (.node gPool6p58_pool58Part0493
    gPool6p58_pool58Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0498 : BasePool := (.leaf ⟨((-4319, -6380, -2992), (-308,
    -3335, 7556),
    (-7040, 4060, 1505)), 2, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0499 : BasePool := (.leaf ⟨((-4851, -6618, -990), (1782,
    -99, -8070), (6450,
    -4950, 1485)), 0, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0500 : BasePool := (.node gPool6p58_pool58Part0498
    gPool6p58_pool58Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0501 : BasePool := (.leaf ⟨((7969, -2080, -692), (-2192,
    -7585, -2444), (-20,
    2540, -7865)), 3, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0502 : BasePool := (.leaf ⟨((-1375, -400, -8140), (4400,
    -6985, -400), (-6860,
    -4400, 1375)), 1, 0, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0503 : BasePool := (.node gPool6p58_pool58Part0501
    gPool6p58_pool58Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0504 : BasePool := (.node gPool6p58_pool58Part0500
    gPool6p58_pool58Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0505 : BasePool := (.node gPool6p58_pool58Part0497
    gPool6p58_pool58Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0506 : BasePool := (.node gPool6p58_pool58Part0490
    gPool6p58_pool58Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0507 : BasePool := (.node gPool6p58_pool58Part0475
    gPool6p58_pool58Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0508 : BasePool := (.node gPool6p58_pool58Part0444
    gPool6p58_pool58Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0509 : BasePool := (.node gPool6p58_pool58Part0381
    gPool6p58_pool58Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p58_pool58Part0510 : BasePool := (.node gPool6p58_pool58Part0254
    gPool6p58_pool58Part0509)

/-- Generated certificate root. -/
noncomputable def pool58 : BasePool := gPool6p58_pool58Part0510

theorem pool58_ok : poolValid 19 29 dirs19 dirs29 pool58 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
