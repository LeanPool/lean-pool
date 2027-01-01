/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p88 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool88` for the quad geo pool6p88 case. -/
noncomputable abbrev gPool6p88_pool88_part_0000 : BasePool := (.leaf ⟨((2783, 7756, -640), (4756,
    -2233, -6380), (-6160, 1780, -5215)), 3, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0001 : BasePool := (.leaf ⟨((-7895, -2048, 1336), (640,
    -6089, -5552), (2360, -5200, 5975)), 1, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0002 : BasePool := (.node gPool6p88_pool88_part_0000
    gPool6p88_pool88_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0003 : BasePool := (.leaf ⟨((5249, -6040, -2068),
    (-232, 2495, -7876), (6380, 5060, 1415)), 1, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0004 : BasePool := (.leaf ⟨((-3487, 7216, -2020),
    (-5216, -3937, -5060), (-5380, -860, 6215)), 3, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0005 : BasePool := (.node gPool6p88_pool88_part_0003
    gPool6p88_pool88_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0006 : BasePool := (.node gPool6p88_pool88_part_0002
    gPool6p88_pool88_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0007 : BasePool := (.leaf ⟨((-7807,
    1876, -1960), (-2324, -1543, 7780), (1400, 7900, 1985)), 3, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0008 : BasePool := (.leaf ⟨((-6583, 4640,
    1856), (-2080, -5335, 5960), (4544, 4280, 5417)), 1, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0009 : BasePool := (.node gPool6p88_pool88_part_0007
    gPool6p88_pool88_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0010 : BasePool := (.leaf ⟨((-7465,
    1760, 3080), (1760, -4393, 6776), (3080, 6776, 3593)), 1, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0011 : BasePool := (.leaf ⟨((4703, 2540,
    6304), (5260, -6215, -1420), (4304, 4820, -5153)), 2, 2, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0012 : BasePool := (.node gPool6p88_pool88_part_0010
    gPool6p88_pool88_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0013 : BasePool := (.node gPool6p88_pool88_part_0009
    gPool6p88_pool88_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0014 : BasePool := (.node gPool6p88_pool88_part_0006
    gPool6p88_pool88_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0015 : BasePool := (.leaf ⟨((7585, -3188, -784), (3220,
    7609, 212), (640, -500, 8225)), 2, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0016 : BasePool := (.leaf ⟨((-265, 7160, 4120), (-8200,
    -727, 736), (1000, -4064, 7127)), 2, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0017 : BasePool := (.node gPool6p88_pool88_part_0015
    gPool6p88_pool88_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0018 : BasePool := (.leaf ⟨((185, -6020, -5660), (220,
    5663,
    -6016), (8260, -16, 287)), 4, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0019 : BasePool := (.leaf ⟨((-6815,
    -1120, 4540), (3248, 4639, 6020), (-3364, 6748, -3385)), 3, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0020 : BasePool := (.node gPool6p88_pool88_part_0018
    gPool6p88_pool88_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0021 : BasePool := (.node gPool6p88_pool88_part_0017
    gPool6p88_pool88_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0022 : BasePool := (.leaf ⟨((3913, 6416, -3440), (16,
    -3913,
    -7280), (-7280, 3440, -1865)), 3, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0023 : BasePool := (.leaf ⟨((-3031, 6680, 3808), (7192,
    1015, 3944), (2720, 4760, -6185)), 2, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0024 : BasePool := (.node gPool6p88_pool88_part_0022
    gPool6p88_pool88_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0025 : BasePool := (.leaf ⟨((-3167, 6644, 3760), (-5356,
    967, -6220), (-5440, -4820, 3935)), 3, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0026 : BasePool := (.leaf ⟨((1375, 6272, 5204), (4400,
    3871,
    -5828), (-6860, 3740, -2695)), 4, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0027 : BasePool := (.node gPool6p88_pool88_part_0025
    gPool6p88_pool88_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0028 : BasePool := (.node gPool6p88_pool88_part_0024
    gPool6p88_pool88_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0029 : BasePool := (.node gPool6p88_pool88_part_0021
    gPool6p88_pool88_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0030 : BasePool := (.node gPool6p88_pool88_part_0014
    gPool6p88_pool88_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0031 : BasePool := (.leaf ⟨((265, -7160, -4120), (1336,
    4105, -7048), (8152, -440, 1289)),
    2, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0032 : BasePool := (.leaf ⟨((641, 4780, 6712), (-8212,
    -185,
    916), (680, -6740, 4735)), 4, 3, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0033 : BasePool := (.node gPool6p88_pool88_part_0031
    gPool6p88_pool88_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0034 : BasePool := (.leaf ⟨((4729, -1028, -6700), (1660,
    -7745, 2360), (-6572, -2696, -4225)), 2, 1,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0035 : BasePool := (.leaf ⟨((1025, -6476, -5032), (8140,
    185, 1420), (-1000, -5132, 6401)), 3, 6, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0036 : BasePool := (.node gPool6p88_pool88_part_0034
    gPool6p88_pool88_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0037 : BasePool := (.node gPool6p88_pool88_part_0033
    gPool6p88_pool88_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0038 : BasePool := (.leaf ⟨((4831, 5008, 4460), (-3520,
    -2785, 6940), (5708, -5956, 505)),
    2, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0039 : BasePool := (.leaf ⟨((4553, 6496, -2320), (-6304,
    5047, 1760), (2800, 800, 7735)), 3, 4, 9,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0040 : BasePool := (.node gPool6p88_pool88_part_0038
    gPool6p88_pool88_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0041 : BasePool := (.leaf ⟨((1375, -7216, -3788), (4640,
    -2465, 6380), (-6700, -3188, 3641)), 3, 5,
    6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0042 : BasePool := (.leaf ⟨((4487, -4916, -4900), (-116,
    -5887, 5800), (-6940, -3080, -3265)), 3, 4, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0043 : BasePool := (.node gPool6p88_pool88_part_0041
    gPool6p88_pool88_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0044 : BasePool := (.node gPool6p88_pool88_part_0040
    gPool6p88_pool88_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0045 : BasePool := (.node gPool6p88_pool88_part_0037
    gPool6p88_pool88_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0046 : BasePool := (.leaf ⟨((-1145, 4196, 7028), (-6940,
    3265, -3080), (-4340,
    -6328, 3071)), 4, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0047 : BasePool := (.leaf ⟨((1505, -7472, 3196), (-7840,
    -479, 2572), (-2140,
    -3500, -7175)), 4, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0048 : BasePool := (.node gPool6p88_pool88_part_0046
    gPool6p88_pool88_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0049 : BasePool := (.leaf ⟨((2135, 2728, 7504), (1880,
    -7721, 2272), (7760,
    1120, -2615)), 4, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0050 : BasePool := (.leaf ⟨((7585, 2192, 2444), (2080,
    -7969, 692), (2540, -20,
    -7865)), 4, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0051 : BasePool := (.node gPool6p88_pool88_part_0049
    gPool6p88_pool88_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0052 : BasePool := (.node gPool6p88_pool88_part_0048
    gPool6p88_pool88_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0053 : BasePool := (.leaf ⟨((-2425, 5860, -5300), (6404,
    4705, 2272),
    (4628, -3440, -5921)), 4, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0054 : BasePool := (.leaf ⟨((-2183, 7844, -1420), (-7556,
    -1567, 2960),
    (2540, 2080, 7585)), 4, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0055 : BasePool := (.node gPool6p88_pool88_part_0053
    gPool6p88_pool88_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0056 : BasePool := (.leaf ⟨((2183, 2540, -7556), (-1420,
    -7585,
    -2960), (-7844, 2080, -1567)), 2, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0057 : BasePool := (.leaf ⟨((7097, -2780, 3196), (-580,
    -6815,
    -4640), (4196, 3760, -6047)), 4, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0058 : BasePool := (.node gPool6p88_pool88_part_0056
    gPool6p88_pool88_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0059 : BasePool := (.node gPool6p88_pool88_part_0055
    gPool6p88_pool88_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0060 : BasePool := (.node gPool6p88_pool88_part_0052
    gPool6p88_pool88_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0061 : BasePool := (.node gPool6p88_pool88_part_0045
    gPool6p88_pool88_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0062 : BasePool := (.node gPool6p88_pool88_part_0030
    gPool6p88_pool88_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0063 : BasePool := (.leaf ⟨((8135, 1420, 340), (-428,
    479,
    8240), (1396, -8128, 545)), 4, 4, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0064 : BasePool := (.leaf ⟨((-2015,
    -7820, -1760), (-6700, 647, 4796), (-4400, 2596, -6497)), 1, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0065 : BasePool := (.node gPool6p88_pool88_part_0063
    gPool6p88_pool88_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0066 : BasePool := (.leaf ⟨((1337, -7060, 4084), (8020,
    385,
    -1960), (1484, 4280, 6913)), 2, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0067 : BasePool := (.leaf ⟨((-5897,
    -3640, 4504), (3080, -7415, -1960), (4904, 280, 6647)), 3, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0068 : BasePool := (.node gPool6p88_pool88_part_0066
    gPool6p88_pool88_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0069 : BasePool := (.node gPool6p88_pool88_part_0065
    gPool6p88_pool88_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0070 : BasePool := (.leaf ⟨((-545, -8128, 1396), (8240,
    -479, 428), (-340, 1420, 8135)), 3, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0071 : BasePool := (.leaf ⟨((2465,
    -6380, 4640), (-7820, -2617, 556), (1040, -4556, -6817)), 3, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0072 : BasePool := (.node gPool6p88_pool88_part_0070
    gPool6p88_pool88_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0073 : BasePool := (.leaf ⟨((-457,
    -2576, 7840), (-8176, 1207, -80), (-1120, -7760, -2615)), 4, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0074 : BasePool := (.leaf ⟨((-3655,
    2428, -7004), (-5860, -5729, 1072), (-4540, 5440, 4255)), 4, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0075 : BasePool := (.node gPool6p88_pool88_part_0073
    gPool6p88_pool88_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0076 : BasePool := (.node gPool6p88_pool88_part_0072
    gPool6p88_pool88_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0077 : BasePool := (.node gPool6p88_pool88_part_0069
    gPool6p88_pool88_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0078 : BasePool := (.leaf ⟨((-6017, 4456, -3500), (5656,
    4417, -4100), (-340, -5380, -6265)), 1, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0079 : BasePool := (.leaf ⟨((7199, -32, 4060), (-2320,
    -6815, 4060), (3332, -4676, -5945)), 4, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0080 : BasePool := (.node gPool6p88_pool88_part_0078
    gPool6p88_pool88_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0081 : BasePool := (.leaf ⟨((2593, -5260, -5824), (-3500,
    -6265, 4100), (-7024, 1180, -4193)), 4, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0082 : BasePool := (.leaf ⟨((-3871, 1040, -7228), (7072,
    -1505, -4004), (-1820, -8060, -185)), 1, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0083 : BasePool := (.node gPool6p88_pool88_part_0081
    gPool6p88_pool88_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0084 : BasePool := (.node gPool6p88_pool88_part_0080
    gPool6p88_pool88_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0085 : BasePool := (.leaf ⟨((-457, 7840, 2576), (-1120,
    -2615, 7760), (8176, 80, 1207)), 3, 3, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0086 : BasePool := (.leaf ⟨((1705, -1288, 7984), (5240,
    6391, -88), (-6160, 5080, 2135)), 3, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0087 : BasePool := (.node gPool6p88_pool88_part_0085
    gPool6p88_pool88_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0088 : BasePool := (.leaf ⟨((5729, 5860, 1072), (-2428,
    3655, -7004), (-5440, 4540, 4255)), 4, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0089 : BasePool := (.leaf ⟨((2015, 3284, -7312), (-7540,
    3335, -580), (2720, 6812, 3809)), 1, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0090 : BasePool := (.node gPool6p88_pool88_part_0088
    gPool6p88_pool88_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0091 : BasePool := (.node gPool6p88_pool88_part_0087
    gPool6p88_pool88_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0092 : BasePool := (.node gPool6p88_pool88_part_0084
    gPool6p88_pool88_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0093 : BasePool := (.node gPool6p88_pool88_part_0077
    gPool6p88_pool88_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0094 : BasePool := (.leaf ⟨((6815, 1828, 4304), (-580,
    7879,
    -2428), (-4640, 1700,
    6625)), 3, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0095 : BasePool := (.leaf ⟨((-457, -8176, -1120), (2576,
    -1207, 7760), (-7840, 80, 2615)),
    1, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0096 : BasePool := (.node gPool6p88_pool88_part_0094
    gPool6p88_pool88_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0097 : BasePool := (.leaf ⟨((-6905, -1340, 4340), (1988,
    6209, 5080), (-4084, 5288,
    -4865)), 2, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0098 : BasePool := (.leaf ⟨((-1247, -8140, -704), (6380,
    -1415, 5060), (-5104, 220,
    6497)), 3, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0099 : BasePool := (.node gPool6p88_pool88_part_0097
    gPool6p88_pool88_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0100 : BasePool := (.node gPool6p88_pool88_part_0096
    gPool6p88_pool88_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0101 : BasePool := (.leaf ⟨((3937, -7216, -860), (5216,
    3487, -5380),
    (5060, 2020, 6215)), 3, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0102 : BasePool := (.leaf ⟨((7807, 1960, -1876), (-1400,
    -1985, -7900),
    (-2324, 7780, -1543)), 2, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0103 : BasePool := (.node gPool6p88_pool88_part_0101
    gPool6p88_pool88_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0104 : BasePool := (.leaf ⟨((1289, 4280, 6952), (3448,
    -6665,
    3464), (7400, 2360, -2825)), 2, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0105 : BasePool := (.leaf ⟨((-7265, -3200, 2300), (-3760,
    7073,
    -2036), (-1180, -2836, -7673)), 2, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0106 : BasePool := (.node gPool6p88_pool88_part_0104
    gPool6p88_pool88_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0107 : BasePool := (.node gPool6p88_pool88_part_0103
    gPool6p88_pool88_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0108 : BasePool := (.node gPool6p88_pool88_part_0100
    gPool6p88_pool88_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0109 : BasePool := (.leaf ⟨((3335, -6380,
    -4060), (-7340, -1663, -3416), (1820, 4984, -6337)), 3, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0110 : BasePool := (.leaf ⟨((7801, 580,
    -2668), (-2332, -2785, -7424), (-1420, 7760, -2465)), 2, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0111 : BasePool := (.node gPool6p88_pool88_part_0109
    gPool6p88_pool88_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0112 : BasePool := (.leaf ⟨((-4345,
    196, -7028), (4060, 6815, -2320), (5740, -4672, -3679)), 4, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0113 : BasePool := (.leaf ⟨((-3031, -6680,
    -3808), (-7192, 1015, 3944), (-2720, 4760, -6185)), 3, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0114 : BasePool := (.node gPool6p88_pool88_part_0112
    gPool6p88_pool88_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0115 : BasePool := (.node gPool6p88_pool88_part_0111
    gPool6p88_pool88_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0116 : BasePool := (.leaf ⟨((-7295, -2260, -3160), (1964,
    3655, -7148), (3352, -7060, -2689)), 4, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0117 : BasePool := (.leaf ⟨((6583, 1856, 4640), (-4544,
    5417, 4280), (-2080, -5960, 5335)), 4, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0118 : BasePool := (.node gPool6p88_pool88_part_0116
    gPool6p88_pool88_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0119 : BasePool := (.leaf ⟨((6265, 5380, 340), (4100,
    -4417,
    -5656), (-3500, 4456, -6017)), 1, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0120 : BasePool := (.leaf ⟨((5191, 6380, 812), (812, 385,
    -8216), (-6380, 5240, -385)), 4, 3, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0121 : BasePool := (.node gPool6p88_pool88_part_0119
    gPool6p88_pool88_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0122 : BasePool := (.node gPool6p88_pool88_part_0118
    gPool6p88_pool88_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0123 : BasePool := (.node gPool6p88_pool88_part_0115
    gPool6p88_pool88_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0124 : BasePool := (.node gPool6p88_pool88_part_0108
    gPool6p88_pool88_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0125 : BasePool := (.node gPool6p88_pool88_part_0093
    gPool6p88_pool88_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0126 : BasePool := (.node gPool6p88_pool88_part_0062
    gPool6p88_pool88_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0127 : BasePool := (.leaf ⟨((-7393, 2320, 2876), (-3520,
    -2465, -7060),
    (-1124, -7540, 3193)), 3, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0128 : BasePool := (.leaf ⟨((-7745, -2440, 1540), (88,
    -4609, -6860), (2884,
    -6412, 4345)), 3, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0129 : BasePool := (.node gPool6p88_pool88_part_0127
    gPool6p88_pool88_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0130 : BasePool := (.leaf ⟨((4343, 6776, 1880), (-2824,
    -343, 7760), (6440,
    -4720, 2135)), 1, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0131 : BasePool := (.leaf ⟨((-545, -340, -8240), (1396,
    8135, -428), (8128, -1420,
    -479)), 3, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0132 : BasePool := (.node gPool6p88_pool88_part_0130
    gPool6p88_pool88_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0133 : BasePool := (.node gPool6p88_pool88_part_0129
    gPool6p88_pool88_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0134 : BasePool := (.leaf ⟨((7895, 160, 2440), (-2272,
    3529,
    7120), (-904,
    -7472, 3415)), 4, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0135 : BasePool := (.leaf ⟨((7895, 2360, -640), (1336,
    -5975, -5552), (-2048, 5200,
    -6089)), 1, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0136 : BasePool := (.node gPool6p88_pool88_part_0134
    gPool6p88_pool88_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0137 : BasePool := (.leaf ⟨((5281, 6320, -692), (-4192,
    2785, -6556), (-4780,
    4540, 4985)), 3, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0138 : BasePool := (.leaf ⟨((1991, -4820, -6412), (4588,
    -4735, 4984), (-6580,
    -4760, 1535)), 3, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0139 : BasePool := (.node gPool6p88_pool88_part_0137
    gPool6p88_pool88_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0140 : BasePool := (.node gPool6p88_pool88_part_0136
    gPool6p88_pool88_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0141 : BasePool := (.node gPool6p88_pool88_part_0133
    gPool6p88_pool88_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0142 : BasePool := (.leaf ⟨((-2881, 3080, -7108), (-7592,
    385, 3244), (1540, 7660, 2695)), 1, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0143 : BasePool := (.leaf ⟨((-6983, -4340, -844), (-3860,
    5215,
    5120), (-2156, 4720, -6433)), 2, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0144 : BasePool := (.node gPool6p88_pool88_part_0142
    gPool6p88_pool88_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0145 : BasePool := (.leaf ⟨((-4031, 7108, 1240), (580,
    1735,
    -8060), (-7192, -3844, -1345)), 1, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0146 : BasePool := (.leaf ⟨((-5879, 328, -5800), (4280,
    -5335,
    -4640), (-3928, -6304, 3625)), 2, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0147 : BasePool := (.node gPool6p88_pool88_part_0145
    gPool6p88_pool88_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0148 : BasePool := (.node gPool6p88_pool88_part_0144
    gPool6p88_pool88_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0149 : BasePool := (.leaf ⟨((-6185, -3160, 4480),
    (-5464, 4105, -4648), (-448, -6440, -5161)), 3, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0150 : BasePool := (.leaf ⟨((-7745, -1540, -2440),
    (892, 5369, -6220), (2744, -6092, -4865)), 4, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0151 : BasePool := (.node gPool6p88_pool88_part_0149
    gPool6p88_pool88_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0152 : BasePool := (.leaf ⟨((-5575, -4796,
    3772), (5860, -2785, 5120), (-1700, 6128, 5279)), 4, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0153 : BasePool := (.leaf ⟨((449, 1180, -8168),
    (932, -8135, -1124), (-8200, -860, -575)), 4, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0154 : BasePool := (.node gPool6p88_pool88_part_0152
    gPool6p88_pool88_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0155 : BasePool := (.node gPool6p88_pool88_part_0151
    gPool6p88_pool88_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0156 : BasePool := (.node gPool6p88_pool88_part_0148
    gPool6p88_pool88_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0157 : BasePool := (.node gPool6p88_pool88_part_0141
    gPool6p88_pool88_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0158 : BasePool := (.leaf ⟨((4487, 4916, 4900), (116,
    -5887,
    5800), (6940, -3080, -3265)), 2, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0159 : BasePool := (.leaf ⟨((1975, 3200, 7360), (7808,
    -2519, -1000), (1856, 7192, -3625)), 3, 4, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0160 : BasePool := (.node gPool6p88_pool88_part_0158
    gPool6p88_pool88_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0161 : BasePool := (.leaf ⟨((1289, 7400, 3448), (-6952,
    2825, -3464), (-4280, -2360, 6665)), 2, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0162 : BasePool := (.leaf ⟨((449, -8168, -1180), (-8200,
    -575, 860), (-932, 1124, -8135)), 3, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0163 : BasePool := (.node gPool6p88_pool88_part_0161
    gPool6p88_pool88_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0164 : BasePool := (.node gPool6p88_pool88_part_0160
    gPool6p88_pool88_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0165 : BasePool := (.leaf ⟨((-6817, 4556, 1040), (556,
    2617,
    -7820), (-4640, -6380, -2465)), 1, 4,
    7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0166 : BasePool := (.leaf ⟨((-2825, -4504, 6328), (7640,
    -2825, 1400), (1400, 6328, 5129)), 3, 5, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0167 : BasePool := (.node gPool6p88_pool88_part_0165
    gPool6p88_pool88_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0168 : BasePool := (.leaf ⟨((-185, 1420, 8140), (-4780,
    6623, -1264), (-6740, -4736, 673)), 1, 6, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0169 : BasePool := (.leaf ⟨((3935, -1460, 7120), (-724,
    -8135, -1268), (7232, -20, -4001)), 4, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0170 : BasePool := (.node gPool6p88_pool88_part_0168
    gPool6p88_pool88_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0171 : BasePool := (.node gPool6p88_pool88_part_0167
    gPool6p88_pool88_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0172 : BasePool := (.node gPool6p88_pool88_part_0164
    gPool6p88_pool88_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0173 : BasePool := (.leaf ⟨((-4705, 6752, 764), (3760,
    3361,
    -6548), (-5660, -3380, -4985)),
    1, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0174 : BasePool := (.leaf ⟨((-769, -1208, 8140), (-8200,
    -575, -860), (692, -8156, -1145)), 4, 4,
    12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0175 : BasePool := (.node gPool6p88_pool88_part_0173
    gPool6p88_pool88_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0176 : BasePool := (.leaf ⟨((-6559, 4688, -1820), (640,
    3745, 7340), (4988, 5684, -3335)), 2, 1,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0177 : BasePool := (.leaf ⟨((4105, -1336, 7048), (7160,
    265,
    -4120), (440, 8152, 1289)), 3, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0178 : BasePool := (.node gPool6p88_pool88_part_0176
    gPool6p88_pool88_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0179 : BasePool := (.node gPool6p88_pool88_part_0175
    gPool6p88_pool88_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0180 : BasePool := (.leaf ⟨((6535, 4820, -1540), (-3020,
    1697, -7504), (-4060, 6496, 3103)), 4, 5,
    5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0181 : BasePool := (.leaf ⟨((-841, -2320, -7888), (-7312,
    -3415, 1784), (-3760, 7160, -1705)), 1, 2, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0182 : BasePool := (.node gPool6p88_pool88_part_0180
    gPool6p88_pool88_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0183 : BasePool := (.leaf ⟨((4535, 5888, -3616), (-5120,
    -41, -6488), (-4640, 5800, 3625)), 1, 5, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0184 : BasePool := (.leaf ⟨((-1799, 8060, -332), (-5668,
    -1505, -5824), (-5740, -1040, 5855)), 3, 2, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0185 : BasePool := (.node gPool6p88_pool88_part_0183
    gPool6p88_pool88_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0186 : BasePool := (.node gPool6p88_pool88_part_0182
    gPool6p88_pool88_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0187 : BasePool := (.node gPool6p88_pool88_part_0179
    gPool6p88_pool88_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0188 : BasePool := (.node gPool6p88_pool88_part_0172
    gPool6p88_pool88_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0189 : BasePool := (.node gPool6p88_pool88_part_0157
    gPool6p88_pool88_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0190 : BasePool := (.leaf ⟨((-1207, 7760, 2576), (80,
    2615,
    -7840),
    (-8176, -1120, -457)), 1, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0191 : BasePool := (.leaf ⟨((6583, 1856, 4640), (1856,
    6217,
    -5120),
    (-4640, 5120, 4535)), 4, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0192 : BasePool := (.node gPool6p88_pool88_part_0190
    gPool6p88_pool88_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0193 : BasePool := (.leaf ⟨((4663, -5984, -3280), (-5216,
    -5687,
    2960), (-4400, 400, -6985)), 2, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0194 : BasePool := (.leaf ⟨((-5761, -5080, -3052),
    (-3448,
    6335,
    -4036), (4820, -1540, -6535)), 1, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0195 : BasePool := (.node gPool6p88_pool88_part_0193
    gPool6p88_pool88_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0196 : BasePool := (.node gPool6p88_pool88_part_0192
    gPool6p88_pool88_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0197 : BasePool := (.leaf ⟨((-841, -7312, -3760),
    (-2320, -3415, 7160), (-7888, 1784, -1705)), 1, 4, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0198 : BasePool := (.leaf ⟨((5249, 2068, -6040),
    (6380, -1415, 5060), (232, -7876, -2495)), 3, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0199 : BasePool := (.node gPool6p88_pool88_part_0197
    gPool6p88_pool88_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0200 : BasePool := (.leaf ⟨((1537, -8116, 280),
    (116, -263, -8260), (8120, 1540, 65)), 3, 4, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0201 : BasePool := (.leaf ⟨((7175, 4084, -388), (140,
    -1025, -8200), (-4100, 7112, -959)), 3, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0202 : BasePool := (.node gPool6p88_pool88_part_0200
    gPool6p88_pool88_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0203 : BasePool := (.node gPool6p88_pool88_part_0199
    gPool6p88_pool88_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0204 : BasePool := (.node gPool6p88_pool88_part_0196
    gPool6p88_pool88_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0205 : BasePool := (.leaf ⟨((-6905,
    -2260, -3940), (-2836, -3455, 6952), (-3548, 7160, 2111)), 4, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0206 : BasePool := (.leaf ⟨((6905,
    3364, -3052), (-1340, 6815, 4480), (4340, -3248, 6239)), 3, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0207 : BasePool := (.node gPool6p88_pool88_part_0205
    gPool6p88_pool88_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0208 : BasePool := (.leaf ⟨((-4423, 6980, -164), (-3940,
    -2335, 6880), (5764, 3760, 4577)), 2, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0209 : BasePool := (.leaf ⟨((-2111, -7160, 3548), (6952,
    -3455, -2836), (3940, 2260, 6905)), 2, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0210 : BasePool := (.node gPool6p88_pool88_part_0208
    gPool6p88_pool88_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0211 : BasePool := (.node gPool6p88_pool88_part_0207
    gPool6p88_pool88_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0212 : BasePool := (.leaf ⟨((6727, -1564, -4540), (2564,
    7777, 1120), (4060, -2320, 6815)), 4, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0213 : BasePool := (.leaf ⟨((-263, 8084, 1700), (-3284,
    -1663, 7400), (7580, -440, 3265)), 4, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0214 : BasePool := (.node gPool6p88_pool88_part_0212
    gPool6p88_pool88_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0215 : BasePool := (.leaf ⟨((545, 8128, 1396), (-8240,
    479,
    428), (340, -1420, 8135)), 4, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0216 : BasePool := (.leaf ⟨((-1567, 1856, 7900), (-944,
    -8033, 1700), (8060, -580, 1735)), 2, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0217 : BasePool := (.node gPool6p88_pool88_part_0215
    gPool6p88_pool88_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0218 : BasePool := (.node gPool6p88_pool88_part_0214
    gPool6p88_pool88_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0219 : BasePool := (.node gPool6p88_pool88_part_0211
    gPool6p88_pool88_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0220 : BasePool := (.node gPool6p88_pool88_part_0204
    gPool6p88_pool88_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0221 : BasePool := (.leaf ⟨((-575, 5860, -5800), (6044,
    -3655, -4292), (-5608, -4540,
    -4031)), 2, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0222 : BasePool := (.leaf ⟨((-3871, 2272, -6940), (4720,
    -5215, -4340), (-5572, -5996,
    1145)), 3, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0223 : BasePool := (.node gPool6p88_pool88_part_0221
    gPool6p88_pool88_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0224 : BasePool := (.leaf ⟨((1337, 7060, -4084), (-8020,
    385, -1960), (-1484, 4280,
    6913)), 3, 2, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0225 : BasePool := (.leaf ⟨((-2335, 7196, -3328), (3140,
    4025, 6500), (7280, 572, -3871)),
    1, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0226 : BasePool := (.node gPool6p88_pool88_part_0224
    gPool6p88_pool88_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0227 : BasePool := (.node gPool6p88_pool88_part_0223
    gPool6p88_pool88_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0228 : BasePool := (.leaf ⟨((-673, 6100, 5536), (-3020,
    4985, -5860), (-7664,
    -2500, 1823)), 4, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0229 : BasePool := (.leaf ⟨((-1799, -7268, 3500), (-2300,
    -2975, -7360), (7732,
    -2576, -1375)), 2, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0230 : BasePool := (.node gPool6p88_pool88_part_0228
    gPool6p88_pool88_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0231 : BasePool := (.leaf ⟨((7105, -3944, 1508), (-1960,
    -5695, -5660),
    (3740, 4508, -5831)), 2, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0232 : BasePool := (.leaf ⟨((3679, -5740, -4672), (7028,
    4345, 196), (2320,
    -4060, 6815)), 4, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0233 : BasePool := (.node gPool6p88_pool88_part_0231
    gPool6p88_pool88_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0234 : BasePool := (.node gPool6p88_pool88_part_0230
    gPool6p88_pool88_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0235 : BasePool := (.node gPool6p88_pool88_part_0227
    gPool6p88_pool88_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0236 : BasePool := (.leaf ⟨((-263, 3284, -7580), (8084,
    1663, 440), (1700, -7400, -3265)), 3, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0237 : BasePool := (.leaf ⟨((263, 8084, -1700), (-3284,
    1663,
    7400), (7580, 440, 3265)), 2, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0238 : BasePool := (.node gPool6p88_pool88_part_0236
    gPool6p88_pool88_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0239 : BasePool := (.leaf ⟨((1799, -3500, 7268), (7732,
    -1375,
    -2576), (2300, 7360, 2975)), 3, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0240 : BasePool := (.leaf ⟨((5129, -728, -6440), (6440,
    1495, 4960),
    (728, -8096, 1495)), 4, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0241 : BasePool := (.node gPool6p88_pool88_part_0239
    gPool6p88_pool88_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0242 : BasePool := (.node gPool6p88_pool88_part_0238
    gPool6p88_pool88_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0243 : BasePool := (.leaf ⟨((7585, 2960, -1420), (-1856,
    6815,
    4292), (2708, -3620, 6919)), 4, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0244 : BasePool := (.leaf ⟨((-6625, 1424, 4732), (-640,
    -8095, 1540),
    (4900, 868, 6599)), 2, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0245 : BasePool := (.node gPool6p88_pool88_part_0243
    gPool6p88_pool88_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0246 : BasePool := (.leaf ⟨((-4039, -3220, -6452), (6548,
    -4735,
    -1736), (-3020, -5960, 4865)), 2, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0247 : BasePool := (.leaf ⟨((-4927, -1336, 6500), (3464,
    -7423,
    1100), (5660, 3380, 4985)), 1, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0248 : BasePool := (.node gPool6p88_pool88_part_0246
    gPool6p88_pool88_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0249 : BasePool := (.node gPool6p88_pool88_part_0245
    gPool6p88_pool88_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0250 : BasePool := (.node gPool6p88_pool88_part_0242
    gPool6p88_pool88_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0251 : BasePool := (.node gPool6p88_pool88_part_0235
    gPool6p88_pool88_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0252 : BasePool := (.node gPool6p88_pool88_part_0220
    gPool6p88_pool88_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0253 : BasePool := (.node gPool6p88_pool88_part_0189
    gPool6p88_pool88_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0254 : BasePool := (.node gPool6p88_pool88_part_0126
    gPool6p88_pool88_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0255 : BasePool := (.leaf ⟨((1289, 4280, -6952), (3448,
    -6665, -3464), (-7400, -2360, -2825)), 1, 3, 19,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0256 : BasePool := (.leaf ⟨((-7127, -1000, -4064),
    (-4120,
    265, 7160), (-736, 8200, -727)), 3, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0257 : BasePool := (.node gPool6p88_pool88_part_0255
    gPool6p88_pool88_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0258 : BasePool := (.leaf ⟨((-4729, -1028, 6700), (-1660,
    -7745, -2360), (6572, -2696, 4225)), 4, 4, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0259 : BasePool := (.leaf ⟨((-457, -8176, 1120), (2576,
    -1207, -7760), (7840, -80, 2615)), 2, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0260 : BasePool := (.node gPool6p88_pool88_part_0258
    gPool6p88_pool88_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0261 : BasePool := (.node gPool6p88_pool88_part_0257
    gPool6p88_pool88_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0262 : BasePool := (.leaf ⟨((3233, 6100, 4544), (-5300,
    -1735, 6100), (5456, -5300, 3233)), 3, 2,
    3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0263 : BasePool := (.leaf ⟨((-1567, -944, -8060), (1856,
    -8033, 580), (-7900, -1700, 1735)), 4, 4, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0264 : BasePool := (.node gPool6p88_pool88_part_0262
    gPool6p88_pool88_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0265 : BasePool := (.leaf ⟨((1247, 8140, -704), (6380,
    -1415, -5060), (-5104, 220, -6497)), 4, 2,
    20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0266 : BasePool := (.leaf ⟨((-3871, 7228, -1040), (-1820,
    185, 8060), (7072, 4004, 1505)), 4, 4, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0267 : BasePool := (.node gPool6p88_pool88_part_0265
    gPool6p88_pool88_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0268 : BasePool := (.node gPool6p88_pool88_part_0264
    gPool6p88_pool88_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0269 : BasePool := (.node gPool6p88_pool88_part_0261
    gPool6p88_pool88_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0270 : BasePool := (.leaf ⟨((199, 6532, 5060), (5060,
    3905,
    -5240), (-6532, 3224,
    -3905)), 2, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0271 : BasePool := (.leaf ⟨((-3385, -6020, 4540), (-1340,
    -4417, -6856), (7420, -3544,
    833)), 4, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0272 : BasePool := (.node gPool6p88_pool88_part_0270
    gPool6p88_pool88_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0273 : BasePool := (.leaf ⟨((7199, -32, -4060), (-2320,
    -6815, -4060), (-3332, 4676,
    -5945)), 3, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0274 : BasePool := (.leaf ⟨((-6815, 2960, 3620), (-1856,
    -7585, 2708), (4292, 1420,
    6919)), 4, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0275 : BasePool := (.node gPool6p88_pool88_part_0273
    gPool6p88_pool88_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0276 : BasePool := (.node gPool6p88_pool88_part_0272
    gPool6p88_pool88_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0277 : BasePool := (.leaf ⟨((55, -1408, 8144), (-640,
    8119,
    1408), (-8240,
    -640, -55)), 4, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0278 : BasePool := (.leaf ⟨((-2617, -556, 7820), (-4556,
    6817, -1040), (-6380, -4640,
    -2465)), 1, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0279 : BasePool := (.node gPool6p88_pool88_part_0277
    gPool6p88_pool88_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0280 : BasePool := (.leaf ⟨((-2015, 1760, -7820), (-7664,
    -2785, 1348), (-2348,
    7580, 2311)), 3, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0281 : BasePool := (.leaf ⟨((-2015, 7820, -1760), (-2348,
    -2311, -7580), (-7664,
    -1348, 2785)), 3, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0282 : BasePool := (.node gPool6p88_pool88_part_0280
    gPool6p88_pool88_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0283 : BasePool := (.node gPool6p88_pool88_part_0279
    gPool6p88_pool88_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0284 : BasePool := (.node gPool6p88_pool88_part_0276
    gPool6p88_pool88_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0285 : BasePool := (.node gPool6p88_pool88_part_0269
    gPool6p88_pool88_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0286 : BasePool := (.leaf ⟨((1537, -3016, -7540),
    (-3016, 6913, -3380), (7540, 3380, 185)), 4, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0287 : BasePool := (.leaf ⟨((-185, 6740, -4780), (916,
    -4735, -6712), (-8212, -680, -641)), 4, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0288 : BasePool := (.node gPool6p88_pool88_part_0286
    gPool6p88_pool88_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0289 : BasePool := (.leaf ⟨((-3905, 904, -7228),
    (-7160, -1985, 3620), (-1340, 7972, 1721)), 2, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0290 : BasePool := (.leaf ⟨((7265, 2300, -3200), (1180,
    -7673, -2836), (-3760, 2036, -7073)), 2, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0291 : BasePool := (.node gPool6p88_pool88_part_0289
    gPool6p88_pool88_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0292 : BasePool := (.node gPool6p88_pool88_part_0288
    gPool6p88_pool88_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0293 : BasePool := (.leaf ⟨((3713, -7316,
    -1000), (3884, 2887, -6700), (6280, 2540, 4735)), 3, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0294 : BasePool := (.leaf ⟨((3455, 4840, -5740),
    (7192, -319, 4060), (2156, -6692, -4345)), 3, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0295 : BasePool := (.node gPool6p88_pool88_part_0293
    gPool6p88_pool88_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0296 : BasePool := (.leaf ⟨((6815, -4304,
    -1828), (4640, 6625, 1700), (580, -2428, 7879)), 3, 6, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0297 : BasePool := (.leaf ⟨((185, 6740, 4780),
    (916, 4735, -6712), (-8212, 680, -641)), 2, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0298 : BasePool := (.node gPool6p88_pool88_part_0296
    gPool6p88_pool88_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0299 : BasePool := (.node gPool6p88_pool88_part_0295
    gPool6p88_pool88_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0300 : BasePool := (.node gPool6p88_pool88_part_0292
    gPool6p88_pool88_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0301 : BasePool := (.leaf ⟨((2887,
    -2540, 7316), (-6700, -4735, 1000), (3884, -6280, -3713)), 2, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0302 : BasePool := (.leaf ⟨((2345, 7040,
    3640), (-3776, -2345, 6968), (6968, -3640, 2551)), 2, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0303 : BasePool := (.node gPool6p88_pool88_part_0301
    gPool6p88_pool88_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0304 : BasePool := (.leaf ⟨((5855, 5684,
    -1312), (-5740, 5945, 140), (1040, 812, 8159)), 1, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0305 : BasePool := (.leaf ⟨((5569, -1180, 5992),
    (-4508, -6265, 2956), (4120, -5260, -4865)), 3, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0306 : BasePool := (.node gPool6p88_pool88_part_0304
    gPool6p88_pool88_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0307 : BasePool := (.node gPool6p88_pool88_part_0303
    gPool6p88_pool88_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0308 : BasePool := (.leaf ⟨((-263,
    1700, -8084), (-7580, -3265, -440), (-3284, 7400, 1663)), 3, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0309 : BasePool := (.leaf ⟨((-5945,
    5740, 140), (-5684, -5855, -1312), (-812, -1040, 8159)), 2, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0310 : BasePool := (.node gPool6p88_pool88_part_0308
    gPool6p88_pool88_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0311 : BasePool := (.leaf ⟨((7199,
    -4060, 32), (3332, 5945, 4676), (-2320, -4060, 6815)), 1, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0312 : BasePool := (.leaf ⟨((-5249, -2068,
    -6040), (-6380, 1415, 5060), (-232, 7876, -2495)), 4, 4, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0313 : BasePool := (.node gPool6p88_pool88_part_0311
    gPool6p88_pool88_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0314 : BasePool := (.node gPool6p88_pool88_part_0310
    gPool6p88_pool88_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0315 : BasePool := (.node gPool6p88_pool88_part_0307
    gPool6p88_pool88_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0316 : BasePool := (.node gPool6p88_pool88_part_0300
    gPool6p88_pool88_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0317 : BasePool := (.node gPool6p88_pool88_part_0285
    gPool6p88_pool88_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0318 : BasePool := (.leaf ⟨((4127, 6236, 3520), (-764,
    4423,
    -6940), (-7120, 3140, 2785)), 2, 1, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0319 : BasePool := (.leaf ⟨((263, -7580, 3284), (-1700,
    -3265, -7400), (8084, -440, -1663)), 3, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0320 : BasePool := (.node gPool6p88_pool88_part_0318
    gPool6p88_pool88_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0321 : BasePool := (.leaf ⟨((-1145, 4340, -6940), (7028,
    -3071, -3080), (-4196, -6328, -3265)), 4, 1, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0322 : BasePool := (.leaf ⟨((-7945, 2264, 248), (1960,
    7255,
    -3440), (-1160, -3248, -7511)), 1, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0323 : BasePool := (.node gPool6p88_pool88_part_0321
    gPool6p88_pool88_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0324 : BasePool := (.node gPool6p88_pool88_part_0320
    gPool6p88_pool88_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0325 : BasePool := (.leaf ⟨((-3193, 1124, 7540), (-2876,
    7393, -2320), (-7060, -3520, -2465)), 2,
    4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0326 : BasePool := (.leaf ⟨((6905, -4540, -140), (-4508,
    -6881, 800), (-556, -592, -8225)), 2, 4, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0327 : BasePool := (.node gPool6p88_pool88_part_0325
    gPool6p88_pool88_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0328 : BasePool := (.leaf ⟨((-8135, -1396, -428), (340,
    545,
    -8240), (1420, -8128, -479)), 3, 5, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0329 : BasePool := (.leaf ⟨((4639, 3248, -6020), (-1120,
    -6815, -4540), (-6748, 3364, -3385)), 3, 4, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0330 : BasePool := (.node gPool6p88_pool88_part_0328
    gPool6p88_pool88_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0331 : BasePool := (.node gPool6p88_pool88_part_0327
    gPool6p88_pool88_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0332 : BasePool := (.node gPool6p88_pool88_part_0324
    gPool6p88_pool88_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0333 : BasePool := (.leaf ⟨((-8263, 116, -140), (116,
    -1537,
    -8120), (-140, -8120,
    1535)), 2, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0334 : BasePool := (.leaf ⟨((-2465, 7060, 3520), (-116,
    3655, -7412), (-7888, -2260, -991)),
    1, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0335 : BasePool := (.node gPool6p88_pool88_part_0333
    gPool6p88_pool88_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0336 : BasePool := (.leaf ⟨((-3167, 5356, -5440), (-6644,
    967, 4820), (3760, 6220, 3935)),
    2, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0337 : BasePool := (.leaf ⟨((641, 6712, -4780), (-680,
    -4735, -6740), (-8212, 916, 185)), 3, 4, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0338 : BasePool := (.node gPool6p88_pool88_part_0336
    gPool6p88_pool88_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0339 : BasePool := (.node gPool6p88_pool88_part_0335
    gPool6p88_pool88_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0340 : BasePool := (.leaf ⟨((4663, 3280, 5984), (4400,
    -6985, 400), (5216, 2960, -5687)), 2,
    2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0341 : BasePool := (.leaf ⟨((7361, 3352, -1700), (-1240,
    5695, 5860), (3548, -4964, 5575)), 4, 4, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0342 : BasePool := (.node gPool6p88_pool88_part_0340
    gPool6p88_pool88_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0343 : BasePool := (.leaf ⟨((7807, -1960, 1876), (1400,
    -1985, -7900), (2324, 7780, -1543)), 3, 2,
    19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0344 : BasePool := (.leaf ⟨((7801, 1532, 2260), (580,
    -7615,
    3160), (2668, -2824, -7295)), 3, 4, 14,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0345 : BasePool := (.node gPool6p88_pool88_part_0343
    gPool6p88_pool88_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0346 : BasePool := (.node gPool6p88_pool88_part_0342
    gPool6p88_pool88_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0347 : BasePool := (.node gPool6p88_pool88_part_0339
    gPool6p88_pool88_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0348 : BasePool := (.node gPool6p88_pool88_part_0332
    gPool6p88_pool88_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0349 : BasePool := (.leaf ⟨((-4537, -6740, -1516),
    (-6700,
    4735, -1000),
    (1684, 680, -8063)), 3, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0350 : BasePool := (.leaf ⟨((-2695, -3740, -6860),
    (-5828,
    -3871, 4400),
    (-5204, 6272, -1375)), 4, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0351 : BasePool := (.node gPool6p88_pool88_part_0349
    gPool6p88_pool88_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0352 : BasePool := (.leaf ⟨((-3079, -3860, -6628), (1172,
    -7295,
    3704), (-7580, 440, 3265)), 3, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0353 : BasePool := (.leaf ⟨((503, -5960, -5704), (8200,
    -265, 1000),
    (-904, -5720, 5897)), 3, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0354 : BasePool := (.node gPool6p88_pool88_part_0352
    gPool6p88_pool88_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0355 : BasePool := (.node gPool6p88_pool88_part_0351
    gPool6p88_pool88_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0356 : BasePool := (.leaf ⟨((4039, 6548, 3020), (3220,
    -4735, 5960), (6452, -1736, -4865)), 4, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0357 : BasePool := (.leaf ⟨((2135, -6440, 4720), (1880,
    -4343, -6776), (7760, 2824, 343)), 4, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0358 : BasePool := (.node gPool6p88_pool88_part_0356
    gPool6p88_pool88_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0359 : BasePool := (.leaf ⟨((545, -8128, -1396), (8240,
    479, 428), (-340, -1420, 8135)), 1, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0360 : BasePool := (.leaf ⟨((1111, -7280, 3752), (7952,
    1865,
    1264), (-1960, 3440, 7255)), 2, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0361 : BasePool := (.node gPool6p88_pool88_part_0359
    gPool6p88_pool88_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0362 : BasePool := (.node gPool6p88_pool88_part_0358
    gPool6p88_pool88_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0363 : BasePool := (.node gPool6p88_pool88_part_0355
    gPool6p88_pool88_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0364 : BasePool := (.leaf ⟨((-4705, 5860,
    3440), (-6404, -2425, -4628), (-2272, -5300, 5921)), 3, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0365 : BasePool := (.leaf ⟨((-7225, 4012,
    -116), (-1100, -2209, -7888), (-3860, -6880, 2465)), 4, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0366 : BasePool := (.node gPool6p88_pool88_part_0364
    gPool6p88_pool88_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0367 : BasePool := (.leaf ⟨((2881,
    -1540, -7592), (7108, -2695, 3244), (-3080, -7660, 385)), 3, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0368 : BasePool := (.leaf ⟨((-2135,
    7760, -1880), (-7504, -2615, -2272), (-2728, 1120, 7721)), 3, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0369 : BasePool := (.node gPool6p88_pool88_part_0367
    gPool6p88_pool88_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0370 : BasePool := (.node gPool6p88_pool88_part_0366
    gPool6p88_pool88_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0371 : BasePool := (.leaf ⟨((-4865, -1780, -6440), (1460,
    -8057, 1124), (-6520, -476, 5057)), 3, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0372 : BasePool := (.leaf ⟨((-8135, 428, 1396), (-1420,
    -479, -8128), (-340, -8240, 545)), 3, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0373 : BasePool := (.node gPool6p88_pool88_part_0371
    gPool6p88_pool88_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0374 : BasePool := (.leaf ⟨((2113, 1660, 7816), (-5060,
    6535, -20), (-6184, -4780, 2687)), 1, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0375 : BasePool := (.leaf ⟨((-959, -4100, 7112), (388,
    -7175, -4084), (8200, -140, 1025)), 2, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0376 : BasePool := (.node gPool6p88_pool88_part_0374
    gPool6p88_pool88_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0377 : BasePool := (.node gPool6p88_pool88_part_0373
    gPool6p88_pool88_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0378 : BasePool := (.node gPool6p88_pool88_part_0370
    gPool6p88_pool88_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0379 : BasePool := (.node gPool6p88_pool88_part_0363
    gPool6p88_pool88_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0380 : BasePool := (.node gPool6p88_pool88_part_0348
    gPool6p88_pool88_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0381 : BasePool := (.node gPool6p88_pool88_part_0317
    gPool6p88_pool88_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0382 : BasePool := (.leaf ⟨((-6919, -4292, -1420), (3620,
    -6815, 2960),
    (-2708, 1856, 7585)), 3, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0383 : BasePool := (.leaf ⟨((959, -8200, 388), (7112,
    1025,
    4084), (-4100,
    -140, 7175)), 2, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0384 : BasePool := (.node gPool6p88_pool88_part_0382
    gPool6p88_pool88_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0385 : BasePool := (.leaf ⟨((-1415, 220, -8140), (-4708,
    6719, 1000), (6644,
    4808, -1025)), 2, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0386 : BasePool := (.leaf ⟨((-4663, -5216, 4400), (-5984,
    5687, 400), (-3280, -2960,
    -6985)), 3, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0387 : BasePool := (.node gPool6p88_pool88_part_0385
    gPool6p88_pool88_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0388 : BasePool := (.node gPool6p88_pool88_part_0384
    gPool6p88_pool88_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0389 : BasePool := (.leaf ⟨((-5897, -4504, 3640), (4904,
    -6647, -280),
    (3080, 1960, 7415)), 3, 4, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0390 : BasePool := (.leaf ⟨((5855, -1040, 5740), (-1312,
    -8159, -140), (5684,
    -812, -5945)), 4, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0391 : BasePool := (.node gPool6p88_pool88_part_0389
    gPool6p88_pool88_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0392 : BasePool := (.leaf ⟨((-2815, -6028, 4904), (1420,
    4729, 6628),
    (-7640, 3100, -575)), 1, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0393 : BasePool := (.leaf ⟨((-5279, -3772, -5120), (1700,
    5575, -5860),
    (6128, -4796, -2785)), 3, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0394 : BasePool := (.node gPool6p88_pool88_part_0392
    gPool6p88_pool88_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0395 : BasePool := (.node gPool6p88_pool88_part_0391
    gPool6p88_pool88_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0396 : BasePool := (.node gPool6p88_pool88_part_0388
    gPool6p88_pool88_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0397 : BasePool := (.leaf ⟨((-3713, 20, -7384),
    (6740, 3385, -3380), (3016, -7540, -1537)), 4, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0398 : BasePool := (.leaf ⟨((377, 7780, -2764), (580,
    -2785, -7760), (-8236, 160, -673)), 3, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0399 : BasePool := (.node gPool6p88_pool88_part_0397
    gPool6p88_pool88_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0400 : BasePool := (.leaf ⟨((3415, 4232, 6224), (6520,
    1751, -4768), (-3760, 6880, -2615)), 4, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0401 : BasePool := (.leaf ⟨((-4865, -5288, 4084), (-5080,
    6209, 1988), (-4340, -1340, -6905)), 1, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0402 : BasePool := (.node gPool6p88_pool88_part_0400
    gPool6p88_pool88_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0403 : BasePool := (.node gPool6p88_pool88_part_0399
    gPool6p88_pool88_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0404 : BasePool := (.leaf ⟨((-7105, -676,
    -4168), (4060, -3335, -6380), (-1160, -7532, 3199)), 1, 5, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0405 : BasePool := (.leaf ⟨((5279, -5120,
    -3772), (6128, 2785, 4796), (-1700, -5860, 5575)), 3, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0406 : BasePool := (.node gPool6p88_pool88_part_0404
    gPool6p88_pool88_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0407 : BasePool := (.leaf ⟨((-7807,
    -1960, -1876), (-1400, -1985, 7900), (-2324, 7780, 1543)), 1, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0408 : BasePool := (.leaf ⟨((7775, 140,
    2800), (2324, 4295, -6668), (-1568, 7060, 4001)), 2, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0409 : BasePool := (.node gPool6p88_pool88_part_0407
    gPool6p88_pool88_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0410 : BasePool := (.node gPool6p88_pool88_part_0406
    gPool6p88_pool88_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0411 : BasePool := (.node gPool6p88_pool88_part_0403
    gPool6p88_pool88_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0412 : BasePool := (.node gPool6p88_pool88_part_0396
    gPool6p88_pool88_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0413 : BasePool := (.leaf ⟨((4295, -3940, 5860), (5564,
    -2335, -5648), (4348, 6880, 1439)), 2, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0414 : BasePool := (.leaf ⟨((-2695, -6860, -3740), (5204,
    1375, -6272), (5828, -4400, 3871)), 4, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0415 : BasePool := (.node gPool6p88_pool88_part_0413
    gPool6p88_pool88_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0416 : BasePool := (.leaf ⟨((-7111, -2852, 3100), (-3100,
    -575, -7640), (2852, -7736, -575)), 4, 4, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0417 : BasePool := (.leaf ⟨((-2425, -1508, 7756), (7900,
    -319, 2408), (-140, 8120, 1535)), 4, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0418 : BasePool := (.node gPool6p88_pool88_part_0416
    gPool6p88_pool88_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0419 : BasePool := (.node gPool6p88_pool88_part_0415
    gPool6p88_pool88_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0420 : BasePool := (.leaf ⟨((2111, -3548, 7160), (-3940,
    -6905, -2260), (6952, -2836, -3455)), 3,
    4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0421 : BasePool := (.leaf ⟨((1633, 7840, 2044), (7280,
    -2335, 3140), (3556, 1180, -7367)), 1, 2, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0422 : BasePool := (.node gPool6p88_pool88_part_0420
    gPool6p88_pool88_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0423 : BasePool := (.leaf ⟨((3713, 7384, -20), (-3016,
    1537,
    7540), (6740, -3380, 3385)), 4, 1, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0424 : BasePool := (.leaf ⟨((-1079, 1040, 8128), (-6128,
    -5545, -104), (5440, -6040, 1495)), 3, 2, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0425 : BasePool := (.node gPool6p88_pool88_part_0423
    gPool6p88_pool88_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0426 : BasePool := (.node gPool6p88_pool88_part_0422
    gPool6p88_pool88_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0427 : BasePool := (.node gPool6p88_pool88_part_0419
    gPool6p88_pool88_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0428 : BasePool := (.leaf ⟨((-3031, -2720, 7192), (3808,
    6185, 3944), (-6680, 4760,
    -1015)), 4, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0429 : BasePool := (.leaf ⟨((55, -7424, -3632), (640,
    3625,
    -7400), (8240, -232, 599)), 1,
    5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0430 : BasePool := (.node gPool6p88_pool88_part_0428
    gPool6p88_pool88_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0431 : BasePool := (.leaf ⟨((7895, -160, -2440), (2272,
    3529, 7120), (904, -7472, 3415)), 1,
    4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0432 : BasePool := (.leaf ⟨((3031, 7192, -2720), (-6680,
    1015, -4760), (-3808, 3944, 6185)), 1, 4, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0433 : BasePool := (.node gPool6p88_pool88_part_0431
    gPool6p88_pool88_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0434 : BasePool := (.node gPool6p88_pool88_part_0430
    gPool6p88_pool88_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0435 : BasePool := (.leaf ⟨((5879, -1928, 5480), (2440,
    7895, 160), (-5272, 1504, 6185)), 3,
    1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0436 : BasePool := (.leaf ⟨((-185, 4780, 6740), (8212,
    -641,
    680), (916, 6712, -4735)), 2, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0437 : BasePool := (.node gPool6p88_pool88_part_0435
    gPool6p88_pool88_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0438 : BasePool := (.leaf ⟨((959, 7420, 3512), (-4988,
    3335,
    -5684), (-6520, -1460, 4865)), 3, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0439 : BasePool := (.leaf ⟨((185, 4780, -6740), (-8212,
    -641, -680), (-916, 6712, 4735)), 4, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0440 : BasePool := (.node gPool6p88_pool88_part_0438
    gPool6p88_pool88_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0441 : BasePool := (.node gPool6p88_pool88_part_0437
    gPool6p88_pool88_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0442 : BasePool := (.node gPool6p88_pool88_part_0434
    gPool6p88_pool88_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0443 : BasePool := (.node gPool6p88_pool88_part_0427
    gPool6p88_pool88_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0444 : BasePool := (.node gPool6p88_pool88_part_0412
    gPool6p88_pool88_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0445 : BasePool := (.leaf ⟨((2695, 1540, 7660), (1124,
    -8095, 1232), (7732,
    640, -2849)), 1, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0446 : BasePool := (.leaf ⟨((-2617, 556, -7820), (4556,
    6817, -1040), (6380, -4640,
    -2465)), 4, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0447 : BasePool := (.node gPool6p88_pool88_part_0445
    gPool6p88_pool88_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0448 : BasePool := (.leaf ⟨((1823, 640, -8036), (3280,
    -7585, 140), (-7364, -3220,
    -1927)), 4, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0449 : BasePool := (.leaf ⟨((263, -8084, 1700), (3284,
    1663,
    7400), (-7580, 440, 3265)), 3,
    4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0450 : BasePool := (.node gPool6p88_pool88_part_0448
    gPool6p88_pool88_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0451 : BasePool := (.node gPool6p88_pool88_part_0447
    gPool6p88_pool88_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0452 : BasePool := (.leaf ⟨((-3871, 4400, -5828), (6272,
    -1375, -5204), (-3740,
    -6860, -2695)), 2, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0453 : BasePool := (.leaf ⟨((-2617, -556, -7820), (-4556,
    6817, 1040), (6380, 4640,
    -2465)), 2, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0454 : BasePool := (.node gPool6p88_pool88_part_0452
    gPool6p88_pool88_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0455 : BasePool := (.leaf ⟨((1271, 7928, 1960), (8120,
    -1015, -1160), (-872, 2104,
    -7945)), 2, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0456 : BasePool := (.leaf ⟨((-5215, 2272, 5996), (4720,
    -3871, 5572), (4340, 6940,
    1145)), 3, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0457 : BasePool := (.node gPool6p88_pool88_part_0455
    gPool6p88_pool88_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0458 : BasePool := (.node gPool6p88_pool88_part_0454
    gPool6p88_pool88_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0459 : BasePool := (.node gPool6p88_pool88_part_0451
    gPool6p88_pool88_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0460 : BasePool := (.leaf ⟨((967, -5356, 6220), (6644,
    -3167,
    -3760), (4820, 5440, 3935)), 3, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0461 : BasePool := (.leaf ⟨((-457, 8176, -1120), (-2576,
    -1207,
    -7760), (-7840, -80, 2615)), 3, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0462 : BasePool := (.node gPool6p88_pool88_part_0460
    gPool6p88_pool88_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0463 : BasePool := (.leaf ⟨((-5729, -2428, 5440), (-5860,
    3655,
    -4540), (-1072, -7004, -4255)), 3, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0464 : BasePool := (.leaf ⟨((-8135, -428, 1396), (1420,
    -479,
    8128), (-340, 8240, 545)), 1, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0465 : BasePool := (.node gPool6p88_pool88_part_0463
    gPool6p88_pool88_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0466 : BasePool := (.node gPool6p88_pool88_part_0462
    gPool6p88_pool88_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0467 : BasePool := (.leaf ⟨((1735, 6796, 4372), (-7340,
    -545, 3760), (3380, -4672, 5921)), 1, 6, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0468 : BasePool := (.leaf ⟨((-4865, -6440, -1780),
    (-6520,
    5057,
    -476), (1460, 1124, -8057)), 2, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0469 : BasePool := (.node gPool6p88_pool88_part_0467
    gPool6p88_pool88_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0470 : BasePool := (.leaf ⟨((2345, -7040, -3640), (3776,
    -2345,
    6968), (-6968, -3640, 2551)), 3, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0471 : BasePool := (.leaf ⟨((-4673, 6440, 2236), (3640,
    65,
    7420),
    (5764, 5180, -2873)), 3, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0472 : BasePool := (.node gPool6p88_pool88_part_0470
    gPool6p88_pool88_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0473 : BasePool := (.node gPool6p88_pool88_part_0469
    gPool6p88_pool88_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0474 : BasePool := (.node gPool6p88_pool88_part_0466
    gPool6p88_pool88_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0475 : BasePool := (.node gPool6p88_pool88_part_0459
    gPool6p88_pool88_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0476 : BasePool := (.leaf ⟨((-7895, -2272,
    -904), (160, -3529, 7472), (-2440, 7120, 3415)), 4, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0477 : BasePool := (.leaf ⟨((4991, -2488, 6100),
    (-6440, -3455, 3860), (1388, -7084, -4025)), 2, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0478 : BasePool := (.node gPool6p88_pool88_part_0476
    gPool6p88_pool88_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0479 : BasePool := (.leaf ⟨((-5695, -4508,
    -3944), (5660, -5831, -1508), (-1960, -3740, 7105)), 4, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0480 : BasePool := (.leaf ⟨((-1697, 6196,
    5200), (1196, 5447, -6100), (-8000, -500, -2015)), 1, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0481 : BasePool := (.node gPool6p88_pool88_part_0479
    gPool6p88_pool88_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0482 : BasePool := (.node gPool6p88_pool88_part_0478
    gPool6p88_pool88_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0483 : BasePool := (.leaf ⟨((505, -5708, -5956), (-4460,
    4831, -5008), (6940, 3520, -2785)), 2, 6, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0484 : BasePool := (.leaf ⟨((4225, 2360, -6700), (2696,
    -7745, -1028), (-6572, -1660, -4729)), 4, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0485 : BasePool := (.node gPool6p88_pool88_part_0483
    gPool6p88_pool88_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0486 : BasePool := (.leaf ⟨((7175, -4084, 388), (-140,
    -1025, -8200), (4100, 7112, -959)), 2, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0487 : BasePool := (.leaf ⟨((-7807, -1876, 1960), (2324,
    -1543, 7780), (-1400, 7900, 1985)), 2, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0488 : BasePool := (.node gPool6p88_pool88_part_0486
    gPool6p88_pool88_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0489 : BasePool := (.node gPool6p88_pool88_part_0485
    gPool6p88_pool88_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0490 : BasePool := (.node gPool6p88_pool88_part_0482
    gPool6p88_pool88_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0491 : BasePool := (.leaf ⟨((7801, -580, 2668), (2332,
    -2785, -7424), (1420, 7760, -2465)), 3, 2,
    6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0492 : BasePool := (.leaf ⟨((-2755, -5510, -5510),
    (-5510,
    -2755, 5510), (-5510, 5510, -2755)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0493 : BasePool := (.node gPool6p88_pool88_part_0491
    gPool6p88_pool88_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0494 : BasePool := (.leaf ⟨((-2755, -5510, -5510),
    (-5510,
    -2755, 5510), (-5510, 5510, -2755)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0495 : BasePool := (.leaf ⟨((-2755, -5510, -5510),
    (-5510,
    -2755, 5510), (-5510, 5510, -2755)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0496 : BasePool := (.node gPool6p88_pool88_part_0494
    gPool6p88_pool88_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0497 : BasePool := (.node gPool6p88_pool88_part_0493
    gPool6p88_pool88_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0498 : BasePool := (.leaf ⟨((-2755, -5510, -5510),
    (-5510,
    -2755, 5510), (-5510, 5510,
    -2755)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0499 : BasePool := (.leaf ⟨((-2755, -5510, -5510),
    (-5510,
    -2755, 5510), (-5510, 5510,
    -2755)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0500 : BasePool := (.node gPool6p88_pool88_part_0498
    gPool6p88_pool88_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0501 : BasePool := (.leaf ⟨((-2755, -5510, -5510),
    (-5510,
    -2755, 5510), (-5510,
    5510, -2755)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0502 : BasePool := (.leaf ⟨((-2755, -5510, -5510),
    (-5510,
    -2755, 5510), (-5510,
    5510, -2755)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0503 : BasePool := (.node gPool6p88_pool88_part_0501
    gPool6p88_pool88_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0504 : BasePool := (.node gPool6p88_pool88_part_0500
    gPool6p88_pool88_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0505 : BasePool := (.node gPool6p88_pool88_part_0497
    gPool6p88_pool88_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0506 : BasePool := (.node gPool6p88_pool88_part_0490
    gPool6p88_pool88_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0507 : BasePool := (.node gPool6p88_pool88_part_0475
    gPool6p88_pool88_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0508 : BasePool := (.node gPool6p88_pool88_part_0444
    gPool6p88_pool88_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0509 : BasePool := (.node gPool6p88_pool88_part_0381
    gPool6p88_pool88_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p88_pool88_part_0510 : BasePool := (.node gPool6p88_pool88_part_0254
    gPool6p88_pool88_part_0509)

/-- Generated certificate root. -/
noncomputable def pool88 : BasePool := gPool6p88_pool88_part_0510

theorem pool88_ok : poolValid 19 29 dirs19 dirs29 pool88 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
