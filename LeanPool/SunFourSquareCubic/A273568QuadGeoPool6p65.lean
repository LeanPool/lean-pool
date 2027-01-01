/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p65 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool65` for the quad geo pool6p65 case. -/
noncomputable abbrev gPool6p65_pool65_part_0000 : BasePool := (.leaf ⟨((185, 6476, -5132), (-8140,
    1025, 1000), (1420, 5032, 6401)), 2, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0001 : BasePool := (.leaf ⟨((6329, -1628, 5060), (-5060,
    -4255,
    4960), (1628, -6896, -4255)), 3, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0002 : BasePool := (.node gPool6p65_pool65_part_0000
    gPool6p65_pool65_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0003 : BasePool := (.leaf ⟨((-769, 8200, 692), (1208,
    -575,
    8156), (8140, 860, -1145)), 3, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0004 : BasePool := (.leaf ⟨((-6401, -5032, 1420), (-1000,
    -1025,
    -8140), (5132, -6476, 185)), 3, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0005 : BasePool := (.node gPool6p65_pool65_part_0003
    gPool6p65_pool65_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0006 : BasePool := (.node gPool6p65_pool65_part_0002
    gPool6p65_pool65_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0007 : BasePool := (.leaf ⟨((2695, -1540, 7660),
    (-6860, -4345, 1540), (3740, -6860, -2695)), 3, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0008 : BasePool := (.leaf ⟨((1025, -8140, -1000),
    (6476, 185, 5132), (-5032, -1420, 6401)), 1, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0009 : BasePool := (.node gPool6p65_pool65_part_0007
    gPool6p65_pool65_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0010 : BasePool := (.leaf ⟨((-7295, -3860, 440),
    (-2260, 3455, -7160), (3160, -6440, -4105)), 2, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0011 : BasePool := (.leaf ⟨((5215, 6380, 640), (6412,
    -5191, -500), (16, 812, -8225)), 3, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0012 : BasePool := (.node gPool6p65_pool65_part_0010
    gPool6p65_pool65_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0013 : BasePool := (.node gPool6p65_pool65_part_0009
    gPool6p65_pool65_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0014 : BasePool := (.node gPool6p65_pool65_part_0006
    gPool6p65_pool65_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0015 : BasePool := (.leaf ⟨((-4319, 6380,
    2992), (308, -3335, 7556), (7040, 4060, 1505)), 3, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0016 : BasePool := (.leaf ⟨((-1375, 400, 8140),
    (-4400, -6985, -400), (6860, -4400, 1375)), 4, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0017 : BasePool := (.node gPool6p65_pool65_part_0015
    gPool6p65_pool65_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0018 : BasePool := (.leaf ⟨((-6985, 2960,
    3280), (3280, 7585, 140), (-2960, 1420, -7585)), 2, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0019 : BasePool := (.leaf ⟨((-4703, 5260, -4304),
    (-2540, -6215, -4820), (-6304, -1420, 5153)), 1, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0020 : BasePool := (.node gPool6p65_pool65_part_0018
    gPool6p65_pool65_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0021 : BasePool := (.node gPool6p65_pool65_part_0017
    gPool6p65_pool65_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0022 : BasePool := (.leaf ⟨((-5855,
    5740, -1040), (-332, -1799, -8060), (-5824, -5668, 1505)), 1, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0023 : BasePool := (.leaf ⟨((-4295,
    -7052, 364), (-140, 511, 8248), (-7060, 4280, -385)), 1, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0024 : BasePool := (.node gPool6p65_pool65_part_0022
    gPool6p65_pool65_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0025 : BasePool := (.leaf ⟨((7361,
    -220, -3752), (3748, -185, 7364), (-280, -8260, -65)), 2, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0026 : BasePool := (.leaf ⟨((-6847, -4540,
    904), (2500, -4985, -6100), (3896, -4780, 5503)), 2, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0027 : BasePool := (.node gPool6p65_pool65_part_0025
    gPool6p65_pool65_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0028 : BasePool := (.node gPool6p65_pool65_part_0024
    gPool6p65_pool65_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0029 : BasePool := (.node gPool6p65_pool65_part_0021
    gPool6p65_pool65_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0030 : BasePool := (.node gPool6p65_pool65_part_0014
    gPool6p65_pool65_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0031 : BasePool := (.leaf ⟨((-1505, 2992, 7556), (7040,
    4319, -308), (-4060, 6380, -3335)), 2, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0032 : BasePool := (.leaf ⟨((6185, 680, 5440), (680,
    -8233,
    256), (5440, 256, -6217)), 2, 5, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0033 : BasePool := (.node gPool6p65_pool65_part_0031
    gPool6p65_pool65_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0034 : BasePool := (.leaf ⟨((7361, 3352, 1700), (-1240,
    5695, -5860), (-3548, 4964, 5575)), 3, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0035 : BasePool := (.leaf ⟨((-2113, 6184, 5060), (7816,
    2687, -20), (-1660, 4780, -6535)), 3, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0036 : BasePool := (.node gPool6p65_pool65_part_0034
    gPool6p65_pool65_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0037 : BasePool := (.node gPool6p65_pool65_part_0033
    gPool6p65_pool65_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0038 : BasePool := (.leaf ⟨((-65, -280, 8260), (8120,
    1537,
    116), (-1540, 8116, 263)), 3, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0039 : BasePool := (.leaf ⟨((4823, -2720, 6136), (-800,
    -7735, -2800), (6664, 1040, -4777)), 4, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0040 : BasePool := (.node gPool6p65_pool65_part_0038
    gPool6p65_pool65_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0041 : BasePool := (.leaf ⟨((-7337, -400, -3784), (-2320,
    6985, 3760), (3016, 4400, -6313)), 4, 3, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0042 : BasePool := (.leaf ⟨((3625, -7360, -1000), (-1856,
    -1975, 7808), (-7192, -3200, -2519)), 4, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0043 : BasePool := (.node gPool6p65_pool65_part_0041
    gPool6p65_pool65_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0044 : BasePool := (.node gPool6p65_pool65_part_0040
    gPool6p65_pool65_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0045 : BasePool := (.node gPool6p65_pool65_part_0037
    gPool6p65_pool65_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0046 : BasePool := (.leaf ⟨((5057, -476, 6520), (-1124,
    8057, 1460), (-6440, -1780, 4865)),
    4, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0047 : BasePool := (.leaf ⟨((6535, 20, 5060), (2932,
    -6751,
    -3760), (4124, 4768, -5345)), 4, 4, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0048 : BasePool := (.node gPool6p65_pool65_part_0046
    gPool6p65_pool65_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0049 : BasePool := (.leaf ⟨((-6919, -4508, 340), (-2300,
    2975, -7360), (3892, -6256, -3745)), 4, 4,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0050 : BasePool := (.leaf ⟨((-3905, 5240, 5060), (-5368,
    -5951, 2020), (4924, -2332, 6215)), 4, 4, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0051 : BasePool := (.node gPool6p65_pool65_part_0049
    gPool6p65_pool65_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0052 : BasePool := (.node gPool6p65_pool65_part_0048
    gPool6p65_pool65_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0053 : BasePool := (.leaf ⟨((2297, -4196, -6740), (-7804,
    97, -2720), (1460, 7120, -3935)),
    4, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0054 : BasePool := (.leaf ⟨((2135, 6160, -5080), (4720,
    -5215, -4340), (-6440, -1780, -4865)), 3,
    0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0055 : BasePool := (.node gPool6p65_pool65_part_0053
    gPool6p65_pool65_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0056 : BasePool := (.leaf ⟨((2465, 7540, 2320), (-5356,
    -185, 6292), (5792, -3380, 4831)), 4,
    2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0057 : BasePool := (.leaf ⟨((1725, -7794, -2142), (7650,
    867, 3006), (-2610, -2610, 7395)), 0, 5, 1,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0058 : BasePool := (.node gPool6p65_pool65_part_0056
    gPool6p65_pool65_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0059 : BasePool := (.node gPool6p65_pool65_part_0055
    gPool6p65_pool65_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0060 : BasePool := (.node gPool6p65_pool65_part_0052
    gPool6p65_pool65_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0061 : BasePool := (.node gPool6p65_pool65_part_0045
    gPool6p65_pool65_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0062 : BasePool := (.node gPool6p65_pool65_part_0030
    gPool6p65_pool65_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0063 : BasePool := (.leaf ⟨((-2835, 4890, -6030), (-7290,
    531, 3858),
    (2670, 6642, 4131)), 0, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0064 : BasePool := (.leaf ⟨((2465, 6380, 4640), (7820,
    -2617, -556), (1040,
    4556, -6817)), 1, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0065 : BasePool := (.node gPool6p65_pool65_part_0063
    gPool6p65_pool65_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0066 : BasePool := (.leaf ⟨((-1375, 2848, -7636), (-400,
    7711, 2948),
    (8140, 860, -1145)), 3, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0067 : BasePool := (.leaf ⟨((-6905, 3548, -2836), (-3940,
    -2111, 6952), (2260,
    7160, 3455)), 4, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0068 : BasePool := (.node gPool6p65_pool65_part_0066
    gPool6p65_pool65_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0069 : BasePool := (.node gPool6p65_pool65_part_0065
    gPool6p65_pool65_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0070 : BasePool := (.leaf ⟨((5517, -5370, -3006), (1494,
    5085,
    -6342), (5970, 3690, 4365)), 0, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0071 : BasePool := (.leaf ⟨((4077, 5214, 4950), (-6930,
    4365, 1110),
    (-1914, -4698, 6525)), 0, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0072 : BasePool := (.node gPool6p65_pool65_part_0070
    gPool6p65_pool65_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0073 : BasePool := (.leaf ⟨((185, 8060, 1820), (4004,
    1505,
    -7072),
    (-7228, 1040, -3871)), 1, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0074 : BasePool := (.leaf ⟨((-1111, -1960, -7952),
    (-3752,
    7255, -1264),
    (7280, 3440, -1865)), 2, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0075 : BasePool := (.node gPool6p65_pool65_part_0073
    gPool6p65_pool65_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0076 : BasePool := (.node gPool6p65_pool65_part_0072
    gPool6p65_pool65_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0077 : BasePool := (.node gPool6p65_pool65_part_0069
    gPool6p65_pool65_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0078 : BasePool := (.leaf ⟨((1033, 8120, -1144),
    (8200, -1015, 200), (56, -1160, -8183)), 4, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0079 : BasePool := (.leaf ⟨((-5887, -5684, -1160),
    (-3916,
    5113, -5180), (4280, -3140, -6335)), 4, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0080 : BasePool := (.node gPool6p65_pool65_part_0078
    gPool6p65_pool65_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0081 : BasePool := (.leaf ⟨((-4995, -6210, -2190),
    (6390, -5235, 270), (-1590, -1530, 7965)), 0, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0082 : BasePool := (.leaf ⟨((7585, 3280, -140), (2960,
    -6985, -3280), (-1420, 2960, -7585)), 1, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0083 : BasePool := (.node gPool6p65_pool65_part_0081
    gPool6p65_pool65_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0084 : BasePool := (.node gPool6p65_pool65_part_0080
    gPool6p65_pool65_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0085 : BasePool := (.leaf ⟨((-1827, 4350,
    6786), (-6786, 2925, -3702), (-4350, -6390, 2925)), 0, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0086 : BasePool := (.leaf ⟨((3405, 1890,
    -7290), (2862, -7725, -666), (-6966, -2250, -3837)), 0, 3, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0087 : BasePool := (.node gPool6p65_pool65_part_0085
    gPool6p65_pool65_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0088 : BasePool := (.leaf ⟨((6525,
    -1350, -4890), (-5046, -2547, -6030), (-522, 7746, -2835)), 0, 4, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0089 : BasePool := (.leaf ⟨((5575,
    5860, -1700), (4796, -2785, 6128), (3772, -5120, -5279)), 1, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0090 : BasePool := (.node gPool6p65_pool65_part_0088
    gPool6p65_pool65_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0091 : BasePool := (.node gPool6p65_pool65_part_0087
    gPool6p65_pool65_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0092 : BasePool := (.node gPool6p65_pool65_part_0084
    gPool6p65_pool65_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0093 : BasePool := (.node gPool6p65_pool65_part_0077
    gPool6p65_pool65_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0094 : BasePool := (.leaf ⟨((1849, 2260, 7732), (-7468,
    3455, 776), (-3020, -7160, 2815)), 1, 2, 9,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0095 : BasePool := (.leaf ⟨((1271, -1960, 7928), (-872,
    7945, 2104), (-8120, -1160, 1015)), 1, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0096 : BasePool := (.node gPool6p65_pool65_part_0094
    gPool6p65_pool65_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0097 : BasePool := (.leaf ⟨((7871, -2500, -328), (-2428,
    -7225, -3196), (680, 3140, -7615)), 1, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0098 : BasePool := (.leaf ⟨((-65, 3640, -7420), (-6776,
    4225, 2132), (4732, 6100, 2951)), 2, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0099 : BasePool := (.node gPool6p65_pool65_part_0097
    gPool6p65_pool65_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0100 : BasePool := (.node gPool6p65_pool65_part_0096
    gPool6p65_pool65_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0101 : BasePool := (.leaf ⟨((-4151, -7040, 1232), (-5632,
    2345, -5576), (4400, -3640, -5975)), 2, 2, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0102 : BasePool := (.leaf ⟨((-7511, -1400, 3152), (2552,
    2825, 7336), (-2320, 7640, -2135)), 2, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0103 : BasePool := (.node gPool6p65_pool65_part_0101
    gPool6p65_pool65_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0104 : BasePool := (.leaf ⟨((1537, -3380, -7384), (-7540,
    -3385, -20), (-3016, 6740, -3713)), 2, 2, 8,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0105 : BasePool := (.leaf ⟨((5249, 6380, 232), (2068,
    -1415,
    -7876), (-6040, 5060, -2495)), 2, 2, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0106 : BasePool := (.node gPool6p65_pool65_part_0104
    gPool6p65_pool65_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0107 : BasePool := (.node gPool6p65_pool65_part_0103
    gPool6p65_pool65_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0108 : BasePool := (.node gPool6p65_pool65_part_0100
    gPool6p65_pool65_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0109 : BasePool := (.leaf ⟨((-5113, -3140, 5684), (-5180,
    6335, -1160), (-3916,
    -4280, -5887)), 3, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0110 : BasePool := (.leaf ⟨((127, 8264, -20), (7864,
    -127,
    -2540), (-2540, 20,
    -7865)), 3, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0111 : BasePool := (.node gPool6p65_pool65_part_0109
    gPool6p65_pool65_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0112 : BasePool := (.leaf ⟨((6815, 1120, -4540), (-2320,
    7777, -1564), (4060,
    2564, 6727)), 3, 5, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0113 : BasePool := (.leaf ⟨((-1015, 5080, 6440), (-5800,
    -5033, 3056), (5800, -4144,
    4183)), 3, 5, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0114 : BasePool := (.node gPool6p65_pool65_part_0112
    gPool6p65_pool65_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0115 : BasePool := (.node gPool6p65_pool65_part_0111
    gPool6p65_pool65_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0116 : BasePool := (.leaf ⟨((-5879, -5800, -328), (3928,
    -3625, -6304),
    (4280, -4640, 5335)), 4, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0117 : BasePool := (.leaf ⟨((-5887, -5684, -1160), (4084,
    -2887, -6580),
    (4120, -5260, 4865)), 4, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0118 : BasePool := (.node gPool6p65_pool65_part_0116
    gPool6p65_pool65_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0119 : BasePool := (.leaf ⟨((2425, -7900, 140), (-7868,
    -2401, 800),
    (-724, -368, -8225)), 4, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0120 : BasePool := (.leaf ⟨((-4553, -6496, -2320),
    (-6496,
    3103, 4060),
    (-2320, 4060, -6815)), 4, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0121 : BasePool := (.node gPool6p65_pool65_part_0119
    gPool6p65_pool65_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0122 : BasePool := (.node gPool6p65_pool65_part_0118
    gPool6p65_pool65_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0123 : BasePool := (.node gPool6p65_pool65_part_0115
    gPool6p65_pool65_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0124 : BasePool := (.node gPool6p65_pool65_part_0108
    gPool6p65_pool65_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0125 : BasePool := (.node gPool6p65_pool65_part_0093
    gPool6p65_pool65_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0126 : BasePool := (.node gPool6p65_pool65_part_0062
    gPool6p65_pool65_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0127 : BasePool := (.leaf ⟨((5975, 2360, -5200), (-5704,
    2825, -5272), (272, 7400, 3671)), 1, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0128 : BasePool := (.leaf ⟨((-2495, -7876, 232), (5060,
    -1415, 6380), (-6040, 2068, 5249)), 3, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0129 : BasePool := (.node gPool6p65_pool65_part_0127
    gPool6p65_pool65_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0130 : BasePool := (.leaf ⟨((-5855, 4460, -3760), (4276,
    6905, 1532), (3968, -860, -7199)), 4, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0131 : BasePool := (.leaf ⟨((6815, 4640, -580), (1856,
    -3625, -7192), (-4292, 5800, -4031)), 1, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0132 : BasePool := (.node gPool6p65_pool65_part_0130
    gPool6p65_pool65_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0133 : BasePool := (.node gPool6p65_pool65_part_0129
    gPool6p65_pool65_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0134 : BasePool := (.leaf ⟨((-6707, 874, -4750), (-4826,
    -893, 6650), (190, 8170, 1235)), 2, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0135 : BasePool := (.leaf ⟨((-1705, -3760, -7160), (6160,
    -5345, 1340), (-5240, -5060, 3905)), 2, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0136 : BasePool := (.node gPool6p65_pool65_part_0134
    gPool6p65_pool65_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0137 : BasePool := (.leaf ⟨((-5215, -640, -6380), (5120,
    4535, -4640), (3860, -6880, -2465)), 2, 0, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0138 : BasePool := (.leaf ⟨((6381, 3210, 4158), (-4950,
    1485, 6450), (1758, -7470, 3069)), 0, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0139 : BasePool := (.node gPool6p65_pool65_part_0137
    gPool6p65_pool65_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0140 : BasePool := (.node gPool6p65_pool65_part_0136
    gPool6p65_pool65_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0141 : BasePool := (.node gPool6p65_pool65_part_0133
    gPool6p65_pool65_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0142 : BasePool := (.leaf ⟨((3123, 7650, -186), (-7314,
    2925, -2502), (-2250, 1110, 7875)),
    0, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0143 : BasePool := (.leaf ⟨((-1705, 7160, 3760), (5240,
    3905, -5060), (-6160, 1340, -5345)), 2, 0,
    20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0144 : BasePool := (.node gPool6p65_pool65_part_0142
    gPool6p65_pool65_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0145 : BasePool := (.leaf ⟨((4295, 5860, -3940), (-7060,
    3655, -2260), (140, 4540, 6905)), 3, 0,
    14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0146 : BasePool := (.leaf ⟨((2349, -4518, -6510), (7482,
    3501, 270), (2610, -5970, 5085)), 0, 1, 4,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0147 : BasePool := (.node gPool6p65_pool65_part_0145
    gPool6p65_pool65_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0148 : BasePool := (.node gPool6p65_pool65_part_0144
    gPool6p65_pool65_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0149 : BasePool := (.leaf ⟨((-189, -3402, -7530), (-7098,
    -3789, 1890), (-4230, 6510,
    -2835)), 0, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0150 : BasePool := (.leaf ⟨((-4131, 2670, 6642), (6030,
    -2835, 4890), (3858, 7290, -531)),
    0, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0151 : BasePool := (.node gPool6p65_pool65_part_0149
    gPool6p65_pool65_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0152 : BasePool := (.leaf ⟨((-4851, -6450, 1782), (990,
    1485, 8070), (-6618, 4950, -99)),
    0, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0153 : BasePool := (.leaf ⟨((-4803, 4950, 4554), (4554,
    -1725, 6678), (4950, 6390, -1725)), 0, 3,
    17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0154 : BasePool := (.node gPool6p65_pool65_part_0152
    gPool6p65_pool65_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0155 : BasePool := (.node gPool6p65_pool65_part_0151
    gPool6p65_pool65_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0156 : BasePool := (.node gPool6p65_pool65_part_0148
    gPool6p65_pool65_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0157 : BasePool := (.node gPool6p65_pool65_part_0141
    gPool6p65_pool65_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0158 : BasePool := (.leaf ⟨((3935, 3760, -6220), (7120,
    -3415, 2440),
    (-1460, -6520, -4865)), 3, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0159 : BasePool := (.leaf ⟨((7875, 1650, 1890), (2466,
    -6237, -4830), (462,
    5166, -6435)), 0, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0160 : BasePool := (.node gPool6p65_pool65_part_0158
    gPool6p65_pool65_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0161 : BasePool := (.leaf ⟨((-3, 2646, 7830), (-1350,
    -7725,
    2610), (8154,
    -1278, 435)), 0, 1, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0162 : BasePool := (.leaf ⟨((-4365, -6990, 630), (4878,
    -3555, -5646), (5046, -2610,
    6003)), 0, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0163 : BasePool := (.node gPool6p65_pool65_part_0161
    gPool6p65_pool65_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0164 : BasePool := (.node gPool6p65_pool65_part_0160
    gPool6p65_pool65_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0165 : BasePool := (.leaf ⟨((3123, -7650, 186), (7314,
    2925,
    -2502),
    (2250, 1110, 7875)), 0, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0166 : BasePool := (.leaf ⟨((-3, 1350, 8154), (2646,
    7725,
    -1278), (-7830,
    2610, -435)), 0, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0167 : BasePool := (.node gPool6p65_pool65_part_0165
    gPool6p65_pool65_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0168 : BasePool := (.leaf ⟨((435, 7290, 3870), (4698,
    -3405,
    5886), (6786,
    1890, -4323)), 0, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0169 : BasePool := (.leaf ⟨((-4851, 6450, -1782), (-990,
    1485, 8070), (6618, 4950,
    -99)), 0, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0170 : BasePool := (.node gPool6p65_pool65_part_0168
    gPool6p65_pool65_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0171 : BasePool := (.node gPool6p65_pool65_part_0167
    gPool6p65_pool65_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0172 : BasePool := (.node gPool6p65_pool65_part_0164
    gPool6p65_pool65_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0173 : BasePool := (.leaf ⟨((6045, 5310, 1890), (5634,
    -5613,
    -2250), (-162, 2934, -7725)), 0, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0174 : BasePool := (.leaf ⟨((-1375, -7360, 3500), (-2576,
    -2975,
    -7268), (7732, -2300, -1799)), 1, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0175 : BasePool := (.node gPool6p65_pool65_part_0173
    gPool6p65_pool65_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0176 : BasePool := (.leaf ⟨((7393, 2320, -2876), (3520,
    -2465, 7060), (1124, -7540, -3193)), 1, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0177 : BasePool := (.leaf ⟨((-4183, 6440, 3056), (-5800,
    -1015,
    -5800), (-4144, -5080, 5033)), 1, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0178 : BasePool := (.node gPool6p65_pool65_part_0176
    gPool6p65_pool65_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0179 : BasePool := (.node gPool6p65_pool65_part_0175
    gPool6p65_pool65_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0180 : BasePool := (.leaf ⟨((3583, -7400, 844),
    (5480, 1985, -5860), (5044, 3100, 5767)), 1, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0181 : BasePool := (.leaf ⟨((7105, 4060, -1160), (-676,
    3335, 7532), (4168, -6380, 3199)), 1, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0182 : BasePool := (.node gPool6p65_pool65_part_0180
    gPool6p65_pool65_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0183 : BasePool := (.leaf ⟨((-1247, -6380, 5104), (-1100,
    -4985, -6500), (8096, -1660, -97)), 1, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0184 : BasePool := (.leaf ⟨((377, -7540, -3364), (-6100,
    2015,
    -5200), (5564, 2720, -5473)), 1, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0185 : BasePool := (.node gPool6p65_pool65_part_0183
    gPool6p65_pool65_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0186 : BasePool := (.node gPool6p65_pool65_part_0182
    gPool6p65_pool65_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0187 : BasePool := (.node gPool6p65_pool65_part_0179
    gPool6p65_pool65_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0188 : BasePool := (.node gPool6p65_pool65_part_0172
    gPool6p65_pool65_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0189 : BasePool := (.node gPool6p65_pool65_part_0157
    gPool6p65_pool65_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0190 : BasePool := (.leaf ⟨((377, -5260, -6364), (7540,
    2815, -1880), (3364, -5720, 4927)), 1, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0191 : BasePool := (.leaf ⟨((-6751, 20, -4768), (2932,
    6535,
    -4124), (3760, -5060, -5345)), 1, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0192 : BasePool := (.node gPool6p65_pool65_part_0190
    gPool6p65_pool65_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0193 : BasePool := (.leaf ⟨((-3041, 7360, 2212), (5488,
    3745, -4916), (-5380, -340, -6265)), 1, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0194 : BasePool := (.leaf ⟨((41, -5800, 5888), (-6488,
    3625,
    3616), (-5120, -4640, -4535)), 1, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0195 : BasePool := (.node gPool6p65_pool65_part_0193
    gPool6p65_pool65_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0196 : BasePool := (.node gPool6p65_pool65_part_0192
    gPool6p65_pool65_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0197 : BasePool := (.leaf ⟨((4553, 4640, -5104), (6880,
    -2615, 3760), (496, -6320, -5303)), 1, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0198 : BasePool := (.leaf ⟨((-2135, 6160, 5080), (-7984,
    -1705, -1288), (88, -5240, 6391)), 1, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0199 : BasePool := (.node gPool6p65_pool65_part_0197
    gPool6p65_pool65_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0200 : BasePool := (.leaf ⟨((4031, -4540, -5608), (-4292,
    3655, -6044), (5800, 5860, -575)), 1, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0201 : BasePool := (.leaf ⟨((-1415, 8140, 220), (-6644,
    -1025, -4808), (-4708, -1000, 6719)), 1, 3, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0202 : BasePool := (.node gPool6p65_pool65_part_0200
    gPool6p65_pool65_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0203 : BasePool := (.node gPool6p65_pool65_part_0199
    gPool6p65_pool65_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0204 : BasePool := (.node gPool6p65_pool65_part_0196
    gPool6p65_pool65_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0205 : BasePool := (.leaf ⟨((8135, 1124, 932), (-860,
    -575,
    8200), (1180, -8168, -449)), 1, 5, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0206 : BasePool := (.leaf ⟨((7225, 3748, -1436), (2500,
    -1889, 7648), (3140, -7120, -2785)), 1, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0207 : BasePool := (.node gPool6p65_pool65_part_0205
    gPool6p65_pool65_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0208 : BasePool := (.leaf ⟨((-3455, 7468, -776), (-2260,
    -1849, -7732), (-7160, -3020, 2815)), 1, 5, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0209 : BasePool := (.leaf ⟨((1495, -8096, -728), (4960,
    1495, -6440), (6440, 728, 5129)), 1, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0210 : BasePool := (.node gPool6p65_pool65_part_0208
    gPool6p65_pool65_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0211 : BasePool := (.node gPool6p65_pool65_part_0207
    gPool6p65_pool65_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0212 : BasePool := (.leaf ⟨((-3265, 7580, 440), (1700,
    263,
    8084), (7400, 3284, -1663)), 1, 5, 5,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0213 : BasePool := (.leaf ⟨((-6625, -4732, 1424), (-4900,
    6599, -868), (-640, -1540, -8095)), 1, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0214 : BasePool := (.node gPool6p65_pool65_part_0212
    gPool6p65_pool65_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0215 : BasePool := (.leaf ⟨((5945, 5684, 812), (-5740,
    5855,
    1040), (140, -1312, 8159)), 1, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0216 : BasePool := (.leaf ⟨((-1015, 8120, 1160), (-200,
    -1193, 8176), (8200, 976, 343)), 1, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0217 : BasePool := (.node gPool6p65_pool65_part_0215
    gPool6p65_pool65_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0218 : BasePool := (.node gPool6p65_pool65_part_0214
    gPool6p65_pool65_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0219 : BasePool := (.node gPool6p65_pool65_part_0211
    gPool6p65_pool65_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0220 : BasePool := (.node gPool6p65_pool65_part_0204
    gPool6p65_pool65_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0221 : BasePool := (.leaf ⟨((6985, 4336, -848), (-2960,
    3415, -6920), (-3280, 6152,
    4439)), 1, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0222 : BasePool := (.leaf ⟨((3625, -7424, 232), (-640,
    -55,
    8240), (-7400, -3632, -599)),
    1, 6, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0223 : BasePool := (.node gPool6p65_pool65_part_0221
    gPool6p65_pool65_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0224 : BasePool := (.leaf ⟨((575, -6628, 4904), (-3100,
    -4729, -6028), (7640, -1420,
    -2815)), 1, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0225 : BasePool := (.leaf ⟨((7169, 2792, -3020), (-200,
    -5825, -5860), (-4108, 5156,
    -4985)), 2, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0226 : BasePool := (.node gPool6p65_pool65_part_0224
    gPool6p65_pool65_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0227 : BasePool := (.node gPool6p65_pool65_part_0223
    gPool6p65_pool65_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0228 : BasePool := (.leaf ⟨((2297, -7804, -1460), (4196,
    -97, 7120),
    (-6740, -2720, 3935)), 2, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0229 : BasePool := (.leaf ⟨((-3905, -5240, 5060), (5368,
    -5951, -2020),
    (4924, 2332, 6215)), 2, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0230 : BasePool := (.node gPool6p65_pool65_part_0228
    gPool6p65_pool65_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0231 : BasePool := (.leaf ⟨((-5953, -5704, 580), (-2696,
    2047,
    -7540), (5060, -5620, -3335)), 2, 1, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0232 : BasePool := (.leaf ⟨((-7351, -3760, -368), (3632,
    -7255,
    1576), (-1040, 1240, 8105)), 2, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0233 : BasePool := (.node gPool6p65_pool65_part_0231
    gPool6p65_pool65_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0234 : BasePool := (.node gPool6p65_pool65_part_0230
    gPool6p65_pool65_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0235 : BasePool := (.node gPool6p65_pool65_part_0227
    gPool6p65_pool65_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0236 : BasePool := (.leaf ⟨((4553, 4640,
    5104), (-160, 6185, -5480), (-6896, 2920, 3497)), 2, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0237 : BasePool := (.leaf ⟨((2593, 7540, -2176),
    (-4780, 3335, 5860), (6224, -580, 5407)), 2, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0238 : BasePool := (.node gPool6p65_pool65_part_0236
    gPool6p65_pool65_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0239 : BasePool := (.leaf ⟨((-3335, 7540, -580),
    (-3284, -2015, -7312), (-6812, -2720, 3809)), 2, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0240 : BasePool := (.leaf ⟨((-4873, -6280, -2264),
    (-5240, 5335, -3520), (4136, -640, -7127)), 2, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0241 : BasePool := (.node gPool6p65_pool65_part_0239
    gPool6p65_pool65_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0242 : BasePool := (.node gPool6p65_pool65_part_0238
    gPool6p65_pool65_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0243 : BasePool := (.leaf ⟨((6905,
    4460, -860), (-4276, 5855, -3968), (-1532, 3760, 7199)), 2, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0244 : BasePool := (.leaf ⟨((809, 8000,
    1912), (5312, -1975, 6016), (6280, 640, -5335)), 2, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0245 : BasePool := (.node gPool6p65_pool65_part_0243
    gPool6p65_pool65_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0246 : BasePool := (.leaf ⟨((97, -2720,
    -7804), (7120, -3935, 1460), (-4196, -6740, 2297)), 2, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0247 : BasePool := (.leaf ⟨((-5345, 6160,
    1340), (-6304, -5215, -1172), (-28, -1780, 8071)), 2, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0248 : BasePool := (.node gPool6p65_pool65_part_0246
    gPool6p65_pool65_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0249 : BasePool := (.node gPool6p65_pool65_part_0245
    gPool6p65_pool65_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0250 : BasePool := (.node gPool6p65_pool65_part_0242
    gPool6p65_pool65_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0251 : BasePool := (.node gPool6p65_pool65_part_0235
    gPool6p65_pool65_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0252 : BasePool := (.node gPool6p65_pool65_part_0220
    gPool6p65_pool65_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0253 : BasePool := (.node gPool6p65_pool65_part_0189
    gPool6p65_pool65_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0254 : BasePool := (.node gPool6p65_pool65_part_0126
    gPool6p65_pool65_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0255 : BasePool := (.leaf ⟨((2759, -7780, 412), (7612,
    2785,
    1616), (-1660, -160,
    8095)), 2, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0256 : BasePool := (.leaf ⟨((-7879, -580, 2428), (1828,
    -6815, 4304), (1700, 4640, 6625)),
    2, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0257 : BasePool := (.node gPool6p65_pool65_part_0255
    gPool6p65_pool65_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0258 : BasePool := (.leaf ⟨((-1607, -6980, 4124), (-7580,
    2785, 1760), (-2876, -3440,
    -6943)), 2, 2, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0259 : BasePool := (.leaf ⟨((-7511, -80, -3448), (3248,
    2615, -7136), (1160, -7840,
    -2345)), 2, 2, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0260 : BasePool := (.node gPool6p65_pool65_part_0258
    gPool6p65_pool65_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0261 : BasePool := (.node gPool6p65_pool65_part_0257
    gPool6p65_pool65_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0262 : BasePool := (.leaf ⟨((7367, 3140, 2044), (-1180,
    -2335, 7840),
    (3556, -7280, -1633)), 2, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0263 : BasePool := (.leaf ⟨((-5951, -5240, -2332),
    (-5368,
    3905, 4924),
    (-2020, 5060, -6215)), 2, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0264 : BasePool := (.node gPool6p65_pool65_part_0262
    gPool6p65_pool65_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0265 : BasePool := (.leaf ⟨((5057, -6520, -476), (-6440,
    -4865,
    -1780), (1124, 1460, -8057)), 2, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0266 : BasePool := (.leaf ⟨((505, -4460, -6940), (7316,
    3455, -1688),
    (3812, -6040, 4159)), 2, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0267 : BasePool := (.node gPool6p65_pool65_part_0265
    gPool6p65_pool65_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0268 : BasePool := (.node gPool6p65_pool65_part_0264
    gPool6p65_pool65_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0269 : BasePool := (.node gPool6p65_pool65_part_0261
    gPool6p65_pool65_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0270 : BasePool := (.leaf ⟨((-1343, 7900, 2024),
    (1700, -1735, 7900), (7976, 1700, -1343)), 2, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0271 : BasePool := (.leaf ⟨((7609, -500, 3188), (212,
    8225, 784), (-3220, -640, 7585)), 2, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0272 : BasePool := (.node gPool6p65_pool65_part_0270
    gPool6p65_pool65_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0273 : BasePool := (.leaf ⟨((-4087, -6520, 3016),
    (-7160, 3415, -2320), (584, -3760, -7337)), 2, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0274 : BasePool := (.leaf ⟨((-2143, 5120, 6124),
    (-6320, 2785, -4540), (-4876, -5860, 3193)), 2, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0275 : BasePool := (.node gPool6p65_pool65_part_0273
    gPool6p65_pool65_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0276 : BasePool := (.node gPool6p65_pool65_part_0272
    gPool6p65_pool65_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0277 : BasePool := (.leaf ⟨((1015,
    -3944, -7192), (-4760, -6185, 2720), (-6680, 3808, -3031)), 2, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0278 : BasePool := (.leaf ⟨((185, 8060,
    -1820), (-8060, 577, 1736), (1820, 1736, 7873)), 2, 5, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0279 : BasePool := (.node gPool6p65_pool65_part_0277
    gPool6p65_pool65_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0280 : BasePool := (.leaf ⟨((4345, 6412,
    -2884), (6860, -4609, 88), (-1540, -2440, -7745)), 2, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0281 : BasePool := (.leaf ⟨((-2135, -6440,
    -4720), (1880, 4343, -6776), (7760, -2824, 343)), 2, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0282 : BasePool := (.node gPool6p65_pool65_part_0280
    gPool6p65_pool65_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0283 : BasePool := (.node gPool6p65_pool65_part_0279
    gPool6p65_pool65_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0284 : BasePool := (.node gPool6p65_pool65_part_0276
    gPool6p65_pool65_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0285 : BasePool := (.node gPool6p65_pool65_part_0269
    gPool6p65_pool65_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0286 : BasePool := (.leaf ⟨((-6625, -2428, -4304),
    (-1700,
    7879, -1828), (4640, -580, -6815)), 2, 5, 20,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0287 : BasePool := (.leaf ⟨((7415, -280, 3640), (1960,
    -6647, -4504), (3080, 4904, -5897)), 2, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0288 : BasePool := (.node gPool6p65_pool65_part_0286
    gPool6p65_pool65_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0289 : BasePool := (.leaf ⟨((4025, 2564, 6748), (-3140,
    -6335, 4280), (6500, -4648, -2111)), 2, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0290 : BasePool := (.leaf ⟨((1985, -3100, -7400), (-3620,
    6457, -3676), (7160, 4124, 193)), 2, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0291 : BasePool := (.node gPool6p65_pool65_part_0289
    gPool6p65_pool65_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0292 : BasePool := (.node gPool6p65_pool65_part_0288
    gPool6p65_pool65_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0293 : BasePool := (.leaf ⟨((-6215, -4292, 3356), (-5380,
    4031, -4808), (860, -5800, -5825)), 2, 6,
    7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0294 : BasePool := (.leaf ⟨((385, -4280, -7060), (-1960,
    -6913, 4084), (-8020, 1484, -1337)), 2, 6, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0295 : BasePool := (.node gPool6p65_pool65_part_0293
    gPool6p65_pool65_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0296 : BasePool := (.leaf ⟨((1865, -7888, -1616), (-7120,
    -841, -4112), (3760, 2320, -6985)), 2, 6,
    8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0297 : BasePool := (.leaf ⟨((-3455, 4372, 6104), (3860,
    -4729, 5572), (6440, 5180, -65)), 2, 6, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0298 : BasePool := (.node gPool6p65_pool65_part_0296
    gPool6p65_pool65_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0299 : BasePool := (.node gPool6p65_pool65_part_0295
    gPool6p65_pool65_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0300 : BasePool := (.node gPool6p65_pool65_part_0292
    gPool6p65_pool65_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0301 : BasePool := (.leaf ⟨((5335, 6280, -640), (-5240,
    4873, 4136), (3520, -2264,
    7127)), 2, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0302 : BasePool := (.leaf ⟨((-6815, -4640, -580), (2960,
    -3487, -6884), (3620, -5884,
    4537)), 2, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0303 : BasePool := (.node gPool6p65_pool65_part_0301
    gPool6p65_pool65_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0304 : BasePool := (.leaf ⟨((-2815, 4904, 6028), (-7640,
    -575, -3100), (-1420,
    -6628, 4729)), 2, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0305 : BasePool := (.leaf ⟨((7775, 1568, -2324), (-2800,
    4001, -6668), (-140, 7060,
    4295)), 2, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0306 : BasePool := (.node gPool6p65_pool65_part_0304
    gPool6p65_pool65_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0307 : BasePool := (.node gPool6p65_pool65_part_0303
    gPool6p65_pool65_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0308 : BasePool := (.leaf ⟨((-2785, 7664, 1348), (-1760,
    -2015, 7820),
    (7580, 2348, 2311)), 2, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0309 : BasePool := (.leaf ⟨((-1535, 6580, 4760), (6580,
    3847, -3196), (-4760,
    3196, -5953)), 2, 6, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0310 : BasePool := (.node gPool6p65_pool65_part_0308
    gPool6p65_pool65_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0311 : BasePool := (.leaf ⟨((-4105, -5992, -3944),
    (-3160,
    -2569, 7192),
    (-6440, 5080, -1015)), 2, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0312 : BasePool := (.leaf ⟨((-97, -8096, -1660), (-5104,
    -1247, 6380),
    (-6500, 1100, -4985)), 3, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0313 : BasePool := (.node gPool6p65_pool65_part_0311
    gPool6p65_pool65_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0314 : BasePool := (.node gPool6p65_pool65_part_0310
    gPool6p65_pool65_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0315 : BasePool := (.node gPool6p65_pool65_part_0307
    gPool6p65_pool65_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0316 : BasePool := (.node gPool6p65_pool65_part_0300
    gPool6p65_pool65_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0317 : BasePool := (.node gPool6p65_pool65_part_0285
    gPool6p65_pool65_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0318 : BasePool := (.leaf ⟨((2681,
    -6092, -4900), (-7340, -3745, 640), (-2692, 4144, -6625)), 3, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0319 : BasePool := (.leaf ⟨((1697, 6496,
    4820), (7504, -3103, 1540), (3020, 4060, -6535)), 3, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0320 : BasePool := (.node gPool6p65_pool65_part_0318
    gPool6p65_pool65_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0321 : BasePool := (.leaf ⟨((-4535, -6880,
    640), (-1312, 1609, 8000), (-6784, 4288, -1975)), 3, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0322 : BasePool := (.leaf ⟨((-7687, -2516, 1700),
    (2516, -2687, 7400), (-1700, 7400, 3265)), 3, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0323 : BasePool := (.node gPool6p65_pool65_part_0321
    gPool6p65_pool65_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0324 : BasePool := (.node gPool6p65_pool65_part_0320
    gPool6p65_pool65_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0325 : BasePool := (.leaf ⟨((-2495,
    6440, 4540), (7672, 3071, -140), (-1796, 4172, -6905)), 3, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0326 : BasePool := (.leaf ⟨((-4729, 6628,
    -1420), (3100, 575, -7640), (-6028, -4904, -2815)), 3, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0327 : BasePool := (.node gPool6p65_pool65_part_0325
    gPool6p65_pool65_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0328 : BasePool := (.leaf ⟨((7511,
    3448, 80), (1160, -2345, -7840), (-3248, 7136, -2615)), 3, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0329 : BasePool := (.leaf ⟨((3463, 5684,
    4900), (5684, 1537, -5800), (-4900, 5800, -3265)), 3, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0330 : BasePool := (.node gPool6p65_pool65_part_0328
    gPool6p65_pool65_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0331 : BasePool := (.node gPool6p65_pool65_part_0327
    gPool6p65_pool65_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0332 : BasePool := (.node gPool6p65_pool65_part_0324
    gPool6p65_pool65_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0333 : BasePool := (.leaf ⟨((4705, -5860, -3440), (388,
    4409, -6980), (6784, 3812, 2785)), 3, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0334 : BasePool := (.leaf ⟨((-841, 7312, -3760), (2320,
    -3415, -7160), (-7888, -1784, -1705)), 3, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0335 : BasePool := (.node gPool6p65_pool65_part_0333
    gPool6p65_pool65_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0336 : BasePool := (.leaf ⟨((-575, -3100, -7640), (-2852,
    -7111, 3100), (-7736, 2852, -575)), 3, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0337 : BasePool := (.leaf ⟨((-673, 5536, -6100), (-7664,
    1823, 2500), (3020, 5860, 4985)), 3, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0338 : BasePool := (.node gPool6p65_pool65_part_0336
    gPool6p65_pool65_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0339 : BasePool := (.node gPool6p65_pool65_part_0335
    gPool6p65_pool65_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0340 : BasePool := (.leaf ⟨((-1015, 5080, 6440), (7192,
    -2569, 3160), (3944, 5992, -4105)), 3, 1, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0341 : BasePool := (.leaf ⟨((185, 8260, -220), (7364,
    -65,
    3752), (3748, -280, -7361)), 3, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0342 : BasePool := (.node gPool6p65_pool65_part_0340
    gPool6p65_pool65_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0343 : BasePool := (.leaf ⟨((6199, 3200, 4432), (-3968,
    -1975, 6976), (3760, -7360, 55)), 3, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0344 : BasePool := (.leaf ⟨((5303, -6320, -496), (-3760,
    -2615, -6880), (5104, 4640, -4553)), 3, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0345 : BasePool := (.node gPool6p65_pool65_part_0343
    gPool6p65_pool65_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0346 : BasePool := (.node gPool6p65_pool65_part_0342
    gPool6p65_pool65_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0347 : BasePool := (.node gPool6p65_pool65_part_0339
    gPool6p65_pool65_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0348 : BasePool := (.node gPool6p65_pool65_part_0332
    gPool6p65_pool65_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0349 : BasePool := (.leaf ⟨((-727, 8200, -736), (-7160,
    -265, 4120), (4064, 1000, 7127)), 3,
    2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0350 : BasePool := (.leaf ⟨((-2695, -6860, 3740), (5204,
    1375, 6272), (-5828, 4400, 3871)), 3, 2, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0351 : BasePool := (.node gPool6p65_pool65_part_0349
    gPool6p65_pool65_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0352 : BasePool := (.leaf ⟨((-1375, 7360, 3500), (2576,
    -2975, 7268), (7732, 2300, -1799)), 3, 2, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0353 : BasePool := (.leaf ⟨((7615, 2360, -2180), (-2104,
    -575, -7972), (-2428, 7900, 71)), 3, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0354 : BasePool := (.node gPool6p65_pool65_part_0352
    gPool6p65_pool65_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0355 : BasePool := (.node gPool6p65_pool65_part_0351
    gPool6p65_pool65_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0356 : BasePool := (.leaf ⟨((1505, 4060, 7040), (-7556,
    3335, -308), (-2992, -6380, 4319)), 3, 2,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0357 : BasePool := (.leaf ⟨((-41, -5800, -5888), (-6488,
    -3625, 3616), (-5120, 4640, -4535)), 3, 2, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0358 : BasePool := (.node gPool6p65_pool65_part_0356
    gPool6p65_pool65_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0359 : BasePool := (.leaf ⟨((-3671, -5200, 5272), (272,
    -5975, -5704), (7400, -2360, 2825)), 3, 2,
    14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0360 : BasePool := (.leaf ⟨((6583, 4640, -1856), (-2080,
    5335, 5960), (4544, -4280, 5417)), 3, 2, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0361 : BasePool := (.node gPool6p65_pool65_part_0359
    gPool6p65_pool65_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0362 : BasePool := (.node gPool6p65_pool65_part_0358
    gPool6p65_pool65_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0363 : BasePool := (.node gPool6p65_pool65_part_0355
    gPool6p65_pool65_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0364 : BasePool := (.leaf ⟨((-3319, -2360, -7192), (1592,
    -7895, 1856), (-7400,
    -640, 3625)), 3, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0365 : BasePool := (.leaf ⟨((-2143, -5120, -6124), (6320,
    2785, -4540), (4876, -5860,
    3193)), 3, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0366 : BasePool := (.node gPool6p65_pool65_part_0364
    gPool6p65_pool65_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0367 : BasePool := (.leaf ⟨((7585, 2540, 2080), (-2444,
    7865, -692), (-2192, 20,
    7969)), 3, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0368 : BasePool := (.leaf ⟨((1735, -6796, 4372), (7340,
    -545, -3760), (3380, 4672, 5921)),
    3, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0369 : BasePool := (.node gPool6p65_pool65_part_0367
    gPool6p65_pool65_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0370 : BasePool := (.node gPool6p65_pool65_part_0366
    gPool6p65_pool65_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0371 : BasePool := (.leaf ⟨((7265, 2428, 3104), (-1180,
    -4871, 6572), (3760, -6220,
    -3935)), 3, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0372 : BasePool := (.leaf ⟨((-7255, -3632, -1576), (3760,
    -7351, -368), (-1240, -1040,
    8105)), 3, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0373 : BasePool := (.node gPool6p65_pool65_part_0371
    gPool6p65_pool65_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0374 : BasePool := (.leaf ⟨((-6335, -1816, -4988), (1160,
    7105, -4060), (5180,
    -3812, -5191)), 3, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0375 : BasePool := (.leaf ⟨((1015, 3944, 7192), (4760,
    -6185, 2720), (6680, 3808,
    -3031)), 3, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0376 : BasePool := (.node gPool6p65_pool65_part_0374
    gPool6p65_pool65_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0377 : BasePool := (.node gPool6p65_pool65_part_0373
    gPool6p65_pool65_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0378 : BasePool := (.node gPool6p65_pool65_part_0370
    gPool6p65_pool65_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0379 : BasePool := (.node gPool6p65_pool65_part_0363
    gPool6p65_pool65_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0380 : BasePool := (.node gPool6p65_pool65_part_0348
    gPool6p65_pool65_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0381 : BasePool := (.node gPool6p65_pool65_part_0317
    gPool6p65_pool65_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0382 : BasePool := (.leaf ⟨((6905, 556,
    4508), (-140, 8225, -800), (-4540, 592, 6881)), 3, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0383 : BasePool := (.leaf ⟨((2135, 7504, -2728),
    (7760, -2615, -1120), (-1880, -2272, -7721)), 3, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0384 : BasePool := (.node gPool6p65_pool65_part_0382
    gPool6p65_pool65_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0385 : BasePool := (.leaf ⟨((-7895, -1336,
    -2048), (-2360, 5975, 5200), (640, 5552, -6089)), 3, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0386 : BasePool := (.leaf ⟨((-7415, -1960,
    -3080), (280, 6647, -4904), (3640, -4504, -5897)), 3, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0387 : BasePool := (.node gPool6p65_pool65_part_0385
    gPool6p65_pool65_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0388 : BasePool := (.node gPool6p65_pool65_part_0384
    gPool6p65_pool65_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0389 : BasePool := (.leaf ⟨((-7735, -2912, -16), (-2720,
    7241, -2912), (1040, -2720, -7735)), 3, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0390 : BasePool := (.leaf ⟨((-385, 7660, 3080), (6380,
    2233,
    -4756), (-5240, 2156, -6017)), 3, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0391 : BasePool := (.node gPool6p65_pool65_part_0389
    gPool6p65_pool65_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0392 : BasePool := (.leaf ⟨((2593, -2176, -7540), (6224,
    5407, 580), (4780, -5860, 3335)), 4, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0393 : BasePool := (.leaf ⟨((-4039, -6452, 3220), (-3020,
    4865, 5960), (-6548, 1736, -4735)), 4, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0394 : BasePool := (.node gPool6p65_pool65_part_0392
    gPool6p65_pool65_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0395 : BasePool := (.node gPool6p65_pool65_part_0391
    gPool6p65_pool65_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0396 : BasePool := (.node gPool6p65_pool65_part_0388
    gPool6p65_pool65_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0397 : BasePool := (.leaf ⟨((-3871, -5828, -4400),
    (-3740,
    -2695, 6860), (-6272, 5204, -1375)), 4,
    1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0398 : BasePool := (.leaf ⟨((1985, -3620, -7160), (7972,
    1721, 1340), (904, -7228, 3905)), 4, 1, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0399 : BasePool := (.node gPool6p65_pool65_part_0397
    gPool6p65_pool65_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0400 : BasePool := (.leaf ⟨((-553, -3104, -7640), (6496,
    4553, -2320), (5080, -6160, 2135)), 4, 1,
    3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0401 : BasePool := (.leaf ⟨((1193, 7624, -2960), (-4024,
    -2057, -6920), (-7120, 2440, 3415)), 4, 1, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0402 : BasePool := (.node gPool6p65_pool65_part_0400
    gPool6p65_pool65_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0403 : BasePool := (.node gPool6p65_pool65_part_0399
    gPool6p65_pool65_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0404 : BasePool := (.leaf ⟨((1345, 8060, -1240), (5828,
    -71,
    5860), (5704, -1828, -5695)),
    4, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0405 : BasePool := (.leaf ⟨((7775, 2800, -140), (-1568,
    4001, -7060), (-2324, 6668, 4295)), 4, 1,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0406 : BasePool := (.node gPool6p65_pool65_part_0404
    gPool6p65_pool65_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0407 : BasePool := (.leaf ⟨((4535, -5120, -4640), (5888,
    -41, 5800), (-3616, -6488, 3625)), 4, 1,
    15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0408 : BasePool := (.leaf ⟨((-6905, -4540, 140), (-4508,
    6881, 800), (-556, 592, -8225)), 4, 1, 20,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0409 : BasePool := (.node gPool6p65_pool65_part_0407
    gPool6p65_pool65_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0410 : BasePool := (.node gPool6p65_pool65_part_0406
    gPool6p65_pool65_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0411 : BasePool := (.node gPool6p65_pool65_part_0403
    gPool6p65_pool65_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0412 : BasePool := (.node gPool6p65_pool65_part_0396
    gPool6p65_pool65_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0413 : BasePool := (.leaf ⟨((-553, -7640, -3104), (5080,
    2135, -6160), (6496,
    -2320, 4553)), 4, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0414 : BasePool := (.leaf ⟨((7265, 3940, -80), (-3716,
    6905,
    2612), (1312, -2260,
    7841)), 4, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0415 : BasePool := (.node gPool6p65_pool65_part_0413
    gPool6p65_pool65_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0416 : BasePool := (.leaf ⟨((2695, 3740, 6860), (3364,
    -7105, 2552), (7052, 1960,
    -3839)), 4, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0417 : BasePool := (.leaf ⟨((-3233, 5300, 5456), (-6100,
    1735, -5300), (-4544, -6100,
    3233)), 4, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0418 : BasePool := (.node gPool6p65_pool65_part_0416
    gPool6p65_pool65_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0419 : BasePool := (.node gPool6p65_pool65_part_0415
    gPool6p65_pool65_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0420 : BasePool := (.leaf ⟨((-4553, -2800, -6304),
    (-2320,
    7735, -1760),
    (6496, 800, -5047)), 4, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0421 : BasePool := (.leaf ⟨((599, -7400, -3632), (-232,
    3625, -7424), (8240,
    640, 55)), 4, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0422 : BasePool := (.node gPool6p65_pool65_part_0420
    gPool6p65_pool65_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0423 : BasePool := (.leaf ⟨((-727, 8200, 736), (-7160,
    -265,
    -4120), (-4064,
    -1000, 7127)), 4, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0424 : BasePool := (.leaf ⟨((5897, 1000, 5704), (-5720,
    -265, 5960), (904, -8200,
    503)), 4, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0425 : BasePool := (.node gPool6p65_pool65_part_0423
    gPool6p65_pool65_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0426 : BasePool := (.node gPool6p65_pool65_part_0422
    gPool6p65_pool65_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0427 : BasePool := (.node gPool6p65_pool65_part_0419
    gPool6p65_pool65_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0428 : BasePool := (.leaf ⟨((959, 8200, 388), (-7112,
    1025,
    -4084),
    (-4100, 140, 7175)), 4, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0429 : BasePool := (.leaf ⟨((-841, 2320, 7888), (4112,
    6985,
    -1616), (-7120,
    3760, -1865)), 4, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0430 : BasePool := (.node gPool6p65_pool65_part_0428
    gPool6p65_pool65_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0431 : BasePool := (.leaf ⟨((-5887, -4280, 3916), (-1160,
    6335, 5180),
    (-5684, 3140, -5113)), 4, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0432 : BasePool := (.leaf ⟨((-7687, -3020, 316), (-1420,
    2815, -7640),
    (2684, -7160, -3137)), 4, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0433 : BasePool := (.node gPool6p65_pool65_part_0431
    gPool6p65_pool65_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0434 : BasePool := (.node gPool6p65_pool65_part_0430
    gPool6p65_pool65_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0435 : BasePool := (.leaf ⟨((-6185, -5440, 680), (2176,
    -1495, 7832), (-5032, 6040, 2551)), 4, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0436 : BasePool := (.leaf ⟨((5215, -3316, -5488), (-3860,
    4025, -6100), (5120, 6412, 991)), 4, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0437 : BasePool := (.node gPool6p65_pool65_part_0435
    gPool6p65_pool65_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0438 : BasePool := (.leaf ⟨((5575, 3668, -4876), (6100,
    -3199, 4568), (140, -6680, -4865)), 4, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0439 : BasePool := (.leaf ⟨((265, -8200, -1000), (7160,
    727,
    -4064), (4120, -736, 7127)), 4, 5, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0440 : BasePool := (.node gPool6p65_pool65_part_0438
    gPool6p65_pool65_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0441 : BasePool := (.node gPool6p65_pool65_part_0437
    gPool6p65_pool65_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0442 : BasePool := (.node gPool6p65_pool65_part_0434
    gPool6p65_pool65_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0443 : BasePool := (.node gPool6p65_pool65_part_0427
    gPool6p65_pool65_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0444 : BasePool := (.node gPool6p65_pool65_part_0412
    gPool6p65_pool65_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0445 : BasePool := (.leaf ⟨((-5345, -28, -6304), (-1340,
    -8071, 1172), (-6160, 1780, 5215)), 4, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0446 : BasePool := (.leaf ⟨((-6215, -3916, 3788), (-5260,
    2815, -5720), (1420, -6712, -4609)), 4, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0447 : BasePool := (.node gPool6p65_pool65_part_0445
    gPool6p65_pool65_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0448 : BasePool := (.leaf ⟨((-3335, 5684, 4988), (1460,
    -4865, 6520), (7420, 3512, 959)), 4, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0449 : BasePool := (.leaf ⟨((2135, 7984, 88), (6160,
    -1705,
    5240), (5080, -1288, -6391)), 4, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0450 : BasePool := (.node gPool6p65_pool65_part_0448
    gPool6p65_pool65_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0451 : BasePool := (.node gPool6p65_pool65_part_0447
    gPool6p65_pool65_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0452 : BasePool := (.leaf ⟨((2015, -8000, -500), (5200,
    1697, -6196), (6100, 1196, 5447)), 4, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0453 : BasePool := (.leaf ⟨((6815, 196, 4672), (-4060,
    4345,
    5740), (-2320, -7028, 3679)), 4, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0454 : BasePool := (.node gPool6p65_pool65_part_0452
    gPool6p65_pool65_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0455 : BasePool := (.leaf ⟨((1375, 7988, 1616), (6700,
    -2041, 4388), (4640, 580, -6815)), 4, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0456 : BasePool := (.leaf ⟨((6905,
    -140, 4540), (3940, 4295, -5860), (-2260, 7060, 3655)), 4, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0457 : BasePool := (.node gPool6p65_pool65_part_0455
    gPool6p65_pool65_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0458 : BasePool := (.node gPool6p65_pool65_part_0454
    gPool6p65_pool65_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0459 : BasePool := (.node gPool6p65_pool65_part_0451
    gPool6p65_pool65_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0460 : BasePool := (.leaf ⟨((-8135, -1340, 580), (-1156,
    3905, -7192), (892, -7160, -4031)), 1, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0461 : BasePool := (.leaf ⟨((-1415, -5060, -6380), (7876,
    -2495, 232), (-2068, -6040, 5249)), 1, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0462 : BasePool := (.node gPool6p65_pool65_part_0460
    gPool6p65_pool65_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0463 : BasePool := (.leaf ⟨((-5335, 4640, 4280), (2080,
    6583, -4544), (-5960, -1856, -5417)), 1, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0464 : BasePool := (.leaf ⟨((8095, 412, -1616), (-1660,
    2759, -7612), (160, 7780, 2785)), 1, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0465 : BasePool := (.node gPool6p65_pool65_part_0463
    gPool6p65_pool65_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0466 : BasePool := (.node gPool6p65_pool65_part_0462
    gPool6p65_pool65_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0467 : BasePool := (.leaf ⟨((-5855, -5684, -1312),
    (-5740,
    5945, -140), (1040, 812, -8159)), 2, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0468 : BasePool := (.leaf ⟨((-1985, -7400, -3100),
    (-7160,
    193, 4124), (-3620, 3676, -6457)), 2, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0469 : BasePool := (.node gPool6p65_pool65_part_0467
    gPool6p65_pool65_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0470 : BasePool := (.leaf ⟨((545, 5216, 6388), (3760,
    -5855,
    4460), (7340, 2612, -2759)), 2, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0471 : BasePool := (.leaf ⟨((4639, 6020, 3248), (-6748,
    3385, 3364), (1120, -4540, 6815)), 4, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0472 : BasePool := (.node gPool6p65_pool65_part_0470
    gPool6p65_pool65_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0473 : BasePool := (.node gPool6p65_pool65_part_0469
    gPool6p65_pool65_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0474 : BasePool := (.node gPool6p65_pool65_part_0466
    gPool6p65_pool65_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0475 : BasePool := (.node gPool6p65_pool65_part_0459
    gPool6p65_pool65_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0476 : BasePool := (.leaf ⟨((-5975, -3640, 4400), (5576,
    -2345, 5632), (-1232, 7040, 4151)),
    4, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0477 : BasePool := (.leaf ⟨((-6215, 5060, -2020), (860,
    3937, 7216), (5380, 5216, -3487)), 4, 5,
    11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0478 : BasePool := (.node gPool6p65_pool65_part_0476
    gPool6p65_pool65_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0479 : BasePool := (.leaf ⟨((-2465, 7888, -116), (2320,
    841,
    7888), (7540, 2320, -2465)), 1, 5,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0480 : BasePool := (.leaf ⟨((-1485, 6450, -4950), (-990,
    4851, 6618), (8070, 1782, -99)), 0, 5, 12,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0481 : BasePool := (.node gPool6p65_pool65_part_0479
    gPool6p65_pool65_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0482 : BasePool := (.node gPool6p65_pool65_part_0478
    gPool6p65_pool65_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0483 : BasePool := (.leaf ⟨((-4105, -3160, 6440), (-440,
    -7295, -3860), (7160, -2260,
    3455)), 1, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0484 : BasePool := (.leaf ⟨((3555, 4878, -5646), (-6990,
    4365, -630), (2610, 5046, 6003)),
    0, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0485 : BasePool := (.node gPool6p65_pool65_part_0483
    gPool6p65_pool65_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0486 : BasePool := (.leaf ⟨((4169, -3520, 6208), (6208,
    5335, -1144), (-3520, 5240,
    5335)), 2, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0487 : BasePool := (.leaf ⟨((-3625, 7424, -232), (4640,
    2465, 6380), (5800, 2668, -5249)),
    1, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0488 : BasePool := (.node gPool6p65_pool65_part_0486
    gPool6p65_pool65_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0489 : BasePool := (.node gPool6p65_pool65_part_0485
    gPool6p65_pool65_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0490 : BasePool := (.node gPool6p65_pool65_part_0482
    gPool6p65_pool65_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0491 : BasePool := (.leaf ⟨((-4995, 5802, -3114), (-4410,
    -45, 6990), (4890,
    5886, 3123)), 0, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0492 : BasePool := (.leaf ⟨((-915, -630, 8190), (630,
    8211,
    702), (-8190, 702, -861)),
    0, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0493 : BasePool := (.node gPool6p65_pool65_part_0491
    gPool6p65_pool65_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0494 : BasePool := (.leaf ⟨((-7415, 1960, 3080), (-280,
    6647, -4904), (-3640, -4504,
    -5897)), 2, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0495 : BasePool := (.leaf ⟨((-3745, -4688, -5684), (-640,
    6559, -4988), (7340, -1820,
    -3335)), 4, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0496 : BasePool := (.node gPool6p65_pool65_part_0494
    gPool6p65_pool65_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0497 : BasePool := (.node gPool6p65_pool65_part_0493
    gPool6p65_pool65_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0498 : BasePool := (.leaf ⟨((-1025, 8140, -1000), (-140,
    -1025, -8200),
    (-8200, -1000, 265)), 2, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0499 : BasePool := (.leaf ⟨((1015, -5800, -5800), (-8200,
    -575, -860), (200,
    5860, -5825)), 4, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0500 : BasePool := (.node gPool6p65_pool65_part_0498
    gPool6p65_pool65_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0501 : BasePool := (.leaf ⟨((2925, 5454, -5478), (-4350,
    6003, 3654),
    (6390, 1590, 4995)), 0, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0502 : BasePool := (.leaf ⟨((-1725, 126, -8082), (-7650,
    2643, 1674), (2610,
    7830, -435)), 0, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0503 : BasePool := (.node gPool6p65_pool65_part_0501
    gPool6p65_pool65_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0504 : BasePool := (.node gPool6p65_pool65_part_0500
    gPool6p65_pool65_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0505 : BasePool := (.node gPool6p65_pool65_part_0497
    gPool6p65_pool65_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0506 : BasePool := (.node gPool6p65_pool65_part_0490
    gPool6p65_pool65_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0507 : BasePool := (.node gPool6p65_pool65_part_0475
    gPool6p65_pool65_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0508 : BasePool := (.node gPool6p65_pool65_part_0444
    gPool6p65_pool65_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0509 : BasePool := (.node gPool6p65_pool65_part_0381
    gPool6p65_pool65_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p65_pool65_part_0510 : BasePool := (.node gPool6p65_pool65_part_0254
    gPool6p65_pool65_part_0509)

/-- Generated certificate root. -/
noncomputable def pool65 : BasePool := gPool6p65_pool65_part_0510

theorem pool65_ok : poolValid 19 29 dirs19 dirs29 pool65 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
