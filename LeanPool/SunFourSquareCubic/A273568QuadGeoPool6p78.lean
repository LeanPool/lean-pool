/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p78 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool78` for the quad geo pool6p78 case. -/
noncomputable abbrev gPool6p78_pool78Part0000 : BasePool := (.leaf ⟨((-6185, -1688, 5216), (-2920,
    -5641, -5288), (4640, -5800, 3625)), 2, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0001 : BasePool := (.leaf ⟨((6215, -5260, 1420), (-2540,
    -4703,
    -6304), (4820, 4304, -5153)), 2, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0002 : BasePool := (.node gPool6p78_pool78Part0000
    gPool6p78_pool78Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0003 : BasePool := (.leaf ⟨((-545, 8240, 340), (-8128,
    -479,
    -1420), (-1396, -428, 8135)), 3, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0004 : BasePool := (.leaf ⟨((-55, 3760, -7360), (-4432,
    6199, 3200),
    (6976, 3968, 1975)), 3, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0005 : BasePool := (.node gPool6p78_pool78Part0003
    gPool6p78_pool78Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0006 : BasePool := (.node gPool6p78_pool78Part0002
    gPool6p78_pool78Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0007 : BasePool := (.leaf ⟨((-7777, -2336, -1540),
    (-1936,
    7777, -2020), (2020, -1540, -7865)), 3, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0008 : BasePool := (.leaf ⟨((-1961, 4952, -6320), (-5800,
    3625, 4640), (5552, 5536, 2615)), 3, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0009 : BasePool := (.node gPool6p78_pool78Part0007
    gPool6p78_pool78Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0010 : BasePool := (.leaf ⟨((479, 2572, -7840), (3500,
    -7175, -2140), (-7472, -3196, -1505)), 3, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0011 : BasePool := (.leaf ⟨((-8033, 1856, 580), (944,
    1567,
    8060), (1700, 7900, -1735)), 3, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0012 : BasePool := (.node gPool6p78_pool78Part0010
    gPool6p78_pool78Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0013 : BasePool := (.node gPool6p78_pool78Part0009
    gPool6p78_pool78Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0014 : BasePool := (.node gPool6p78_pool78Part0006
    gPool6p78_pool78Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0015 : BasePool := (.leaf ⟨((4417, -6844,
    -1400), (-956, -2233, 7900), (-6920, -4060, -1985)), 3, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0016 : BasePool := (.leaf ⟨((8105, 1240,
    1040), (-1576, 7255, 3632), (-368, -3760, 7351)), 3, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0017 : BasePool := (.node gPool6p78_pool78Part0015
    gPool6p78_pool78Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0018 : BasePool := (.leaf ⟨((-7967, 1340,
    1744), (-1180, -8135, 860), (1856, 580, 8033)), 3, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0019 : BasePool := (.leaf ⟨((-2111, 7160, -3548),
    (-6952, -3455, -2836), (-3940, 2260, 6905)), 3, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0020 : BasePool := (.node gPool6p78_pool78Part0018
    gPool6p78_pool78Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0021 : BasePool := (.node gPool6p78_pool78Part0017
    gPool6p78_pool78Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0022 : BasePool := (.leaf ⟨((-7865,
    -2020, 1540), (-1540, 7777, 2336), (-2020, 1936, -7777)), 3, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0023 : BasePool := (.leaf ⟨((1865, 1264,
    7952), (3440, 7255, -1960), (-7280, 3752, 1111)), 3, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0024 : BasePool := (.node gPool6p78_pool78Part0022
    gPool6p78_pool78Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0025 : BasePool := (.leaf ⟨((-6215,
    4652, 2836), (-4820, -2689, -6152), (-2540, -6280, 4735)), 3, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0026 : BasePool := (.leaf ⟨((7255,
    3440, -1960), (3248, -7511, -1160), (-2264, 248, -7945)), 4, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0027 : BasePool := (.node gPool6p78_pool78Part0025
    gPool6p78_pool78Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0028 : BasePool := (.node gPool6p78_pool78Part0024
    gPool6p78_pool78Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0029 : BasePool := (.node gPool6p78_pool78Part0021
    gPool6p78_pool78Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0030 : BasePool := (.node gPool6p78_pool78Part0014
    gPool6p78_pool78Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0031 : BasePool := (.leaf ⟨((-7615, 580, 3160), (1532,
    7801,
    2260), (-2824, 2668, -7295)), 4, 1,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0032 : BasePool := (.leaf ⟨((7175, -140, -4100), (-1516,
    7585, -2912), (3812, 3280, 6559)), 4, 3, 1,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0033 : BasePool := (.node gPool6p78_pool78Part0031
    gPool6p78_pool78Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0034 : BasePool := (.leaf ⟨((-7199, -2320, 3332), (-32,
    6815, 4676), (-4060, 4060, -5945)), 4, 3, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0035 : BasePool := (.leaf ⟨((8063, 1000, 1516), (-680,
    -4735, 6740), (1684, -6700, -4537)), 4, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0036 : BasePool := (.node gPool6p78_pool78Part0034
    gPool6p78_pool78Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0037 : BasePool := (.node gPool6p78_pool78Part0033
    gPool6p78_pool78Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0038 : BasePool := (.leaf ⟨((4729, -4372, 5180), (-3860,
    3455, 6440), (-5572, -6104, -65)), 4, 4,
    1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0039 : BasePool := (.leaf ⟨((-7511, 3248, 1160), (3440,
    7255, 1960), (-248, 2264, -7945)), 4, 4, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0040 : BasePool := (.node gPool6p78_pool78Part0038
    gPool6p78_pool78Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0041 : BasePool := (.leaf ⟨((4985, -6548, -764), (3380,
    3361, -6752), (5660, 3760, 4705)), 4, 5, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0042 : BasePool := (.leaf ⟨((-6625, -3452, -3536), (1700,
    3961, -7052), (4640, -6380, -2465)), 4, 5, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0043 : BasePool := (.node gPool6p78_pool78Part0041
    gPool6p78_pool78Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0044 : BasePool := (.node gPool6p78_pool78Part0040
    gPool6p78_pool78Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0045 : BasePool := (.node gPool6p78_pool78Part0037
    gPool6p78_pool78Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0046 : BasePool := (.leaf ⟨((-4865, 5684, 3512), (1460,
    -3335, 7420), (6520, 4988,
    959)), 4, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0047 : BasePool := (.leaf ⟨((7295, 2668, 2824), (-2260,
    7801, -1532), (-3160, 580, 7615)),
    4, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0048 : BasePool := (.node gPool6p78_pool78Part0046
    gPool6p78_pool78Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0049 : BasePool := (.leaf ⟨((-6215, -4924, -2332), (5060,
    -3905, -5240), (2020, -5368,
    5951)), 4, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0050 : BasePool := (.leaf ⟨((6985, 4400, -400), (3760,
    -6313, -3784), (-2320, 3016,
    -7337)), 4, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0051 : BasePool := (.node gPool6p78_pool78Part0049
    gPool6p78_pool78Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0052 : BasePool := (.node gPool6p78_pool78Part0048
    gPool6p78_pool78Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0053 : BasePool := (.leaf ⟨((-2015, 7820, 1760), (6700,
    647,
    4796),
    (4400, 2596, -6497)), 4, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0054 : BasePool := (.leaf ⟨((6525, -2610, -4350), (4722,
    5715, 3654), (1854,
    -5370, 6003)), 0, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0055 : BasePool := (.node gPool6p78_pool78Part0053
    gPool6p78_pool78Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0056 : BasePool := (.leaf ⟨((599, 3632, -7400), (8240,
    -55,
    640), (232,
    -7424, -3625)), 2, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0057 : BasePool := (.leaf ⟨((-1799, 868, -8020), (7780,
    -1985, -1960), (-2132,
    -7976, -385)), 2, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0058 : BasePool := (.node gPool6p78_pool78Part0056
    gPool6p78_pool78Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0059 : BasePool := (.node gPool6p78_pool78Part0055
    gPool6p78_pool78Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0060 : BasePool := (.node gPool6p78_pool78Part0052
    gPool6p78_pool78Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0061 : BasePool := (.node gPool6p78_pool78Part0045
    gPool6p78_pool78Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0062 : BasePool := (.node gPool6p78_pool78Part0030
    gPool6p78_pool78Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0063 : BasePool := (.leaf ⟨((959, 7112,
    -4100), (8200, -1025, 140), (-388, -4084, -7175)), 2, 1, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0064 : BasePool := (.leaf ⟨((41, 5120, -6488),
    (5888, 4535, 3616), (5800, -4640, -3625)), 2, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0065 : BasePool := (.node gPool6p78_pool78Part0063
    gPool6p78_pool78Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0066 : BasePool := (.leaf ⟨((8095, 160, -1660),
    (-1616, 2785, -7612), (412, 7780, 2759)), 2, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0067 : BasePool := (.leaf ⟨((2465, 7820, -1040), (-6380,
    2617, 4556), (4640, -556, 6817)), 2, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0068 : BasePool := (.node gPool6p78_pool78Part0066
    gPool6p78_pool78Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0069 : BasePool := (.node gPool6p78_pool78Part0065
    gPool6p78_pool78Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0070 : BasePool := (.leaf ⟨((-1663, -8084, -440),
    (3284, -263, -7580), (7400, -1700, 3265)), 4, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0071 : BasePool := (.leaf ⟨((5945, 5740, 140), (4060,
    -4345, 5740), (4060, -4060, -5945)), 3, 0, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0072 : BasePool := (.node gPool6p78_pool78Part0070
    gPool6p78_pool78Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0073 : BasePool := (.leaf ⟨((-2183, -7844, 1420),
    (7556, -1567, 2960), (-2540, 2080, 7585)), 1, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0074 : BasePool := (.leaf ⟨((-7777, 2336, 1540), (1936,
    7777, -2020), (-2020, -1540, -7865)), 2, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0075 : BasePool := (.node gPool6p78_pool78Part0073
    gPool6p78_pool78Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0076 : BasePool := (.node gPool6p78_pool78Part0072
    gPool6p78_pool78Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0077 : BasePool := (.node gPool6p78_pool78Part0069
    gPool6p78_pool78Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0078 : BasePool := (.leaf ⟨((7801,
    -2668, 580), (-1420, -2465, 7760), (-2332, -7424, -2785)), 3, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0079 : BasePool := (.leaf ⟨((-7337,
    -3016, -2320), (3784, -6313, -3760), (-400, -4400, 6985)), 4, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0080 : BasePool := (.node gPool6p78_pool78Part0078
    gPool6p78_pool78Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0081 : BasePool := (.leaf ⟨((-2111, -6952, -3940), (7160,
    -3455, 2260), (-3548, -2836, 6905)), 4, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0082 : BasePool := (.leaf ⟨((2849, -7732, -640), (7660,
    2695, 1540), (-1232, -1124, 8095)), 1, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0083 : BasePool := (.node gPool6p78_pool78Part0081
    gPool6p78_pool78Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0084 : BasePool := (.node gPool6p78_pool78Part0080
    gPool6p78_pool78Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0085 : BasePool := (.leaf ⟨((4865, -6220, -2440), (-6092,
    -5369, 1540), (-2744, 892, -7745)), 1, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0086 : BasePool := (.leaf ⟨((511, 8248, 140), (-4280,
    385,
    -7060), (-7052, 364, 4295)), 2, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0087 : BasePool := (.node gPool6p78_pool78Part0085
    gPool6p78_pool78Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0088 : BasePool := (.leaf ⟨((4927, 3464, -5660), (1336,
    -7423, -3380), (-6500, 1100, -4985)), 3, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0089 : BasePool := (.leaf ⟨((-2615, 6320, -4640), (5552,
    -1961, -5800), (-5536, -4952, -3625)), 3, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0090 : BasePool := (.node gPool6p78_pool78Part0088
    gPool6p78_pool78Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0091 : BasePool := (.node gPool6p78_pool78Part0087
    gPool6p78_pool78Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0092 : BasePool := (.node gPool6p78_pool78Part0084
    gPool6p78_pool78Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0093 : BasePool := (.node gPool6p78_pool78Part0077
    gPool6p78_pool78Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0094 : BasePool := (.leaf ⟨((-4995, -2562, -6066), (6210,
    -4365, -3270), (-2190, -6534,
    4563)), 0, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0095 : BasePool := (.leaf ⟨((505, 6940, -4460), (3812,
    -4159, -6040), (-7316, -1688,
    -3455)), 1, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0096 : BasePool := (.node gPool6p78_pool78Part0094
    gPool6p78_pool78Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0097 : BasePool := (.leaf ⟨((-4423, -2836, 6380), (-6836,
    223, -4640), (1420,
    -7760, -2465)), 1, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0098 : BasePool := (.leaf ⟨((-4345, 6860, -1540), (6412,
    4609, 2440), (2884, 88,
    -7745)), 1, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0099 : BasePool := (.node gPool6p78_pool78Part0097
    gPool6p78_pool78Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0100 : BasePool := (.node gPool6p78_pool78Part0096
    gPool6p78_pool78Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0101 : BasePool := (.leaf ⟨((-3641, 3188, 6700), (-6380,
    2465, -4640),
    (-3788, -7216, 1375)), 3, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0102 : BasePool := (.leaf ⟨((6185, 3808, 3944), (2720,
    3031,
    -7192), (-4760,
    6680, 1015)), 3, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0103 : BasePool := (.node gPool6p78_pool78Part0101
    gPool6p78_pool78Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0104 : BasePool := (.leaf ⟨((575, 3100, 7640), (6628,
    -4729,
    1420), (4904,
    6028, -2815)), 3, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0105 : BasePool := (.leaf ⟨((4985, -3380, 5660), (-6548,
    -3361, 3760), (764, -6752,
    -4705)), 3, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0106 : BasePool := (.node gPool6p78_pool78Part0104
    gPool6p78_pool78Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0107 : BasePool := (.node gPool6p78_pool78Part0103
    gPool6p78_pool78Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0108 : BasePool := (.node gPool6p78_pool78Part0100
    gPool6p78_pool78Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0109 : BasePool := (.leaf ⟨((-5345, -1340, 6160), (-6044,
    3385,
    -4508), (-1792, -7420, -3169)), 1, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0110 : BasePool := (.leaf ⟨((-5369, 6100, -1508), (5908,
    4225,
    -3944), (-2140, -3640, -7105)), 1, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0111 : BasePool := (.node gPool6p78_pool78Part0109
    gPool6p78_pool78Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0112 : BasePool := (.leaf ⟨((-4703, -6304, -2540), (4304,
    -5153, 4820), (-5260, 1420, 6215)), 3, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0113 : BasePool := (.leaf ⟨((-4031, 4292, 5800), (5380,
    6215,
    -860), (-4808, 3356, -5825)), 3, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0114 : BasePool := (.node gPool6p78_pool78Part0112
    gPool6p78_pool78Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0115 : BasePool := (.node gPool6p78_pool78Part0111
    gPool6p78_pool78Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0116 : BasePool := (.leaf ⟨((4639, 6020, -3248),
    (-6748, 3385, -3364), (-1120, 4540, 6815)), 3, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0117 : BasePool := (.leaf ⟨((4439, -6152, -3280),
    (-6920, -3415, -2960), (848, 4336, -6985)), 3, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0118 : BasePool := (.node gPool6p78_pool78Part0116
    gPool6p78_pool78Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0119 : BasePool := (.leaf ⟨((-7111, -2852,
    -3100), (-3100, -575, 7640), (-2852, 7736, -575)), 3, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0120 : BasePool := (.leaf ⟨((7255, 1240, 3760),
    (3928, -1271, -7160), (-496, 8072, -1705)), 1, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0121 : BasePool := (.node gPool6p78_pool78Part0119
    gPool6p78_pool78Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0122 : BasePool := (.node gPool6p78_pool78Part0118
    gPool6p78_pool78Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0123 : BasePool := (.node gPool6p78_pool78Part0115
    gPool6p78_pool78Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0124 : BasePool := (.node gPool6p78_pool78Part0108
    gPool6p78_pool78Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0125 : BasePool := (.node gPool6p78_pool78Part0093
    gPool6p78_pool78Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0126 : BasePool := (.node gPool6p78_pool78Part0062
    gPool6p78_pool78Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0127 : BasePool := (.leaf ⟨((-1485, -7050, 4050), (-6450,
    -1485, -4950), (4950, -4050, -5235)), 0,
    0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0128 : BasePool := (.leaf ⟨((-4985, 3380, 5660), (4540,
    -3385, 6020), (4780, 6740, 185)), 4, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0129 : BasePool := (.node gPool6p78_pool78Part0127
    gPool6p78_pool78Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0130 : BasePool := (.leaf ⟨((5235, -4950, -4050), (6390,
    4269, 3042), (270, -5058, 6531)), 0, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0131 : BasePool := (.leaf ⟨((6003, -5370, -1854), (-3654,
    -5715, 4722), (-4350, -2610, -6525)), 0, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0132 : BasePool := (.node gPool6p78_pool78Part0130
    gPool6p78_pool78Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0133 : BasePool := (.node gPool6p78_pool78Part0129
    gPool6p78_pool78Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0134 : BasePool := (.leaf ⟨((-3031, -3808, 6680), (2720,
    6185, 4760), (-7192, 3944, -1015)), 1, 1,
    12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0135 : BasePool := (.leaf ⟨((-6815, 580, -4640), (4388,
    -2041, -6700), (-1616, -7988, 1375)), 1, 1, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0136 : BasePool := (.node gPool6p78_pool78Part0134
    gPool6p78_pool78Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0137 : BasePool := (.leaf ⟨((1505, 7040, -4060), (2992,
    -4319, -6380), (-7556, -308, -3335)), 1, 1,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0138 : BasePool := (.leaf ⟨((-6815, 4480, -1340), (-3248,
    -6239, -4340), (-3364, -3052, 6905)), 1, 1, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0139 : BasePool := (.node gPool6p78_pool78Part0137
    gPool6p78_pool78Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0140 : BasePool := (.node gPool6p78_pool78Part0136
    gPool6p78_pool78Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0141 : BasePool := (.node gPool6p78_pool78Part0133
    gPool6p78_pool78Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0142 : BasePool := (.leaf ⟨((-6049, -5632, 20), (2320,
    -2465, 7540), (-5132, 5524,
    3385)), 1, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0143 : BasePool := (.leaf ⟨((-7225, 1100, 3860), (-1012,
    -8191, 440), (3884, -88, 7295)),
    1, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0144 : BasePool := (.node gPool6p78_pool78Part0142
    gPool6p78_pool78Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0145 : BasePool := (.leaf ⟨((-6905, -4340, -1340),
    (-4084,
    4865, 5288), (-1988, 5080,
    -6209)), 1, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0146 : BasePool := (.leaf ⟨((1663, -440, -8084), (-7400,
    3265, -1700), (3284, 7580, 263)),
    1, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0147 : BasePool := (.node gPool6p78_pool78Part0145
    gPool6p78_pool78Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0148 : BasePool := (.node gPool6p78_pool78Part0144
    gPool6p78_pool78Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0149 : BasePool := (.leaf ⟨((4423, 6940, -764), (3140,
    -2785, -7120), (-6236, 3520,
    -4127)), 1, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0150 : BasePool := (.leaf ⟨((3463, 4900, -5684), (-4900,
    -3265, -5800), (-5684, 5800,
    1537)), 1, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0151 : BasePool := (.node gPool6p78_pool78Part0149
    gPool6p78_pool78Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0152 : BasePool := (.leaf ⟨((6727, 1564, 4540), (-2564,
    7777, 1120), (-4060, -2320,
    6815)), 1, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0153 : BasePool := (.leaf ⟨((-7175, 1516, -3812), (140,
    -7585, -3280), (-4100, -2912,
    6559)), 1, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0154 : BasePool := (.node gPool6p78_pool78Part0152
    gPool6p78_pool78Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0155 : BasePool := (.node gPool6p78_pool78Part0151
    gPool6p78_pool78Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0156 : BasePool := (.node gPool6p78_pool78Part0148
    gPool6p78_pool78Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0157 : BasePool := (.node gPool6p78_pool78Part0141
    gPool6p78_pool78Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0158 : BasePool := (.leaf ⟨((-5945, -3332, -4676), (4060,
    -7199, -32), (-4060, -2320, 6815)), 1, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0159 : BasePool := (.leaf ⟨((-7415, -2408, -2744), (-280,
    6569,
    -5008), (3640, -4400, -5975)), 1, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0160 : BasePool := (.node gPool6p78_pool78Part0158
    gPool6p78_pool78Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0161 : BasePool := (.leaf ⟨((4865, 6452, 1736), (-3020,
    4039, -6548), (-5960, 3220, 4735)), 1, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0162 : BasePool := (.leaf ⟨((1145, 2948, -7636), (-860,
    7711,
    2848), (8140, 400, 1375)), 1, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0163 : BasePool := (.node gPool6p78_pool78Part0161
    gPool6p78_pool78Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0164 : BasePool := (.node gPool6p78_pool78Part0160
    gPool6p78_pool78Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0165 : BasePool := (.leaf ⟨((7175, -388, -4084),
    (-4100, -959, -7112), (-140, 8200, -1025)), 1, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0166 : BasePool := (.leaf ⟨((6535, -3020, 4060),
    (-4820, -1697, 6496), (-1540, -7504, -3103)), 1, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0167 : BasePool := (.node gPool6p78_pool78Part0165
    gPool6p78_pool78Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0168 : BasePool := (.leaf ⟨((4535, 5120,
    4640), (-5120, 6217, -1856), (-4640, -1856, 6583)), 1, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0169 : BasePool := (.leaf ⟨((7393, -2876,
    -2320), (-1124, 3193, -7540), (3520, 7060, 2465)), 2, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0170 : BasePool := (.node gPool6p78_pool78Part0168
    gPool6p78_pool78Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0171 : BasePool := (.node gPool6p78_pool78Part0167
    gPool6p78_pool78Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0172 : BasePool := (.node gPool6p78_pool78Part0164
    gPool6p78_pool78Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0173 : BasePool := (.leaf ⟨((-647, 5404, -6220), (7004,
    3647, 2440), (4340, -5080, -4865)), 2, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0174 : BasePool := (.leaf ⟨((1207, -80, -8176), (7760,
    2615,
    1120), (2576, -7840, 457)), 2, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0175 : BasePool := (.node gPool6p78_pool78Part0173
    gPool6p78_pool78Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0176 : BasePool := (.leaf ⟨((4345, 5740, -4060), (-7028,
    3679, -2320), (196, 4672, 6815)), 2, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0177 : BasePool := (.leaf ⟨((-7255,
    -1960, -3440), (-3752, 1111, 7280), (-1264, 7952, -1865)), 2, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0178 : BasePool := (.node gPool6p78_pool78Part0176
    gPool6p78_pool78Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0179 : BasePool := (.node gPool6p78_pool78Part0175
    gPool6p78_pool78Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0180 : BasePool := (.leaf ⟨((3455, 1688, -7316), (-6040,
    -4159, -3812), (-4460, 6940, -505)), 2, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0181 : BasePool := (.leaf ⟨((5215, 6304, 1172), (6160,
    -5345, 1340), (1780, 28, -8071)), 2, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0182 : BasePool := (.node gPool6p78_pool78Part0180
    gPool6p78_pool78Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0183 : BasePool := (.leaf ⟨((-6215, -4652, -2836), (4820,
    -2689, -6152), (2540, -6280, 4735)), 2, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0184 : BasePool := (.leaf ⟨((-2495, 2428, 7496), (-5060,
    -6521, 428), (6040, -4460, 3455)), 2, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0185 : BasePool := (.node gPool6p78_pool78Part0183
    gPool6p78_pool78Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0186 : BasePool := (.node gPool6p78_pool78Part0182
    gPool6p78_pool78Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0187 : BasePool := (.node gPool6p78_pool78Part0179
    gPool6p78_pool78Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0188 : BasePool := (.node gPool6p78_pool78Part0172
    gPool6p78_pool78Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0189 : BasePool := (.node gPool6p78_pool78Part0157
    gPool6p78_pool78Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0190 : BasePool := (.leaf ⟨((6215, 2020, 5060), (-2332,
    -5951, 5240), (4924, -5368,
    -3905)), 3, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0191 : BasePool := (.leaf ⟨((319, 8120, -1508), (8008,
    65,
    2044), (2020, -1540, -7865)), 3,
    2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0192 : BasePool := (.node gPool6p78_pool78Part0190
    gPool6p78_pool78Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0193 : BasePool := (.leaf ⟨((5729, 5440, -2428), (1072,
    -4255, -7004), (-5860, 4540, -3655)),
    3, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0194 : BasePool := (.leaf ⟨((5249, -6380, -232), (5932,
    4985, -2876), (2360, 1660, 7745)), 3, 3,
    11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0195 : BasePool := (.node gPool6p78_pool78Part0193
    gPool6p78_pool78Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0196 : BasePool := (.node gPool6p78_pool78Part0192
    gPool6p78_pool78Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0197 : BasePool := (.leaf ⟨((4663, -3280, -5984), (-4400,
    -6985, 400), (-5216, 2960,
    -5687)), 3, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0198 : BasePool := (.leaf ⟨((-6905, 3716, -2612), (-3940,
    -7265, 80), (-2260, 1312,
    7841)), 3, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0199 : BasePool := (.node gPool6p78_pool78Part0197
    gPool6p78_pool78Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0200 : BasePool := (.leaf ⟨((6265, 4916, 2212), (340,
    -3745,
    7360), (5380, -5488,
    -3041)), 3, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0201 : BasePool := (.leaf ⟨((2015, 6100, -5200), (7540,
    377,
    3364), (2720, -5564, -5473)),
    3, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0202 : BasePool := (.node gPool6p78_pool78Part0200
    gPool6p78_pool78Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0203 : BasePool := (.node gPool6p78_pool78Part0199
    gPool6p78_pool78Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0204 : BasePool := (.node gPool6p78_pool78Part0196
    gPool6p78_pool78Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0205 : BasePool := (.leaf ⟨((3265, 7580, -440), (1700,
    -263,
    8084), (7400,
    -3284, -1663)), 3, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0206 : BasePool := (.leaf ⟨((-1495, -8096, 728), (4960,
    -1495, -6440), (6440, -728,
    5129)), 3, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0207 : BasePool := (.node gPool6p78_pool78Part0205
    gPool6p78_pool78Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0208 : BasePool := (.leaf ⟨((-7615, 2428, -2104), (-2180,
    71, 7972), (2360, 7900,
    575)), 3, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0209 : BasePool := (.leaf ⟨((-1505, -5668, 5824), (8060,
    -1799, 332), (1040, 5740, 5855)),
    3, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0210 : BasePool := (.node gPool6p78_pool78Part0208
    gPool6p78_pool78Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0211 : BasePool := (.node gPool6p78_pool78Part0207
    gPool6p78_pool78Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0212 : BasePool := (.leaf ⟨((-1145, -6940, 4340), (-4196,
    -3265, -6328), (7028,
    -3080, -3071)), 4, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0213 : BasePool := (.leaf ⟨((6697, 4760, 896), (-4760,
    6185,
    2720), (896, -2720,
    7753)), 4, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0214 : BasePool := (.node gPool6p78_pool78Part0212
    gPool6p78_pool78Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0215 : BasePool := (.leaf ⟨((-575, 2360, -7900), (-2104,
    7615, 2428), (7972, 2180,
    71)), 4, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0216 : BasePool := (.leaf ⟨((4865, 5260, 4120), (-2956,
    6265, -4508), (-5992, 1180, 5569)), 4,
    2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0217 : BasePool := (.node gPool6p78_pool78Part0215
    gPool6p78_pool78Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0218 : BasePool := (.node gPool6p78_pool78Part0214
    gPool6p78_pool78Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0219 : BasePool := (.node gPool6p78_pool78Part0211
    gPool6p78_pool78Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0220 : BasePool := (.node gPool6p78_pool78Part0204
    gPool6p78_pool78Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0221 : BasePool := (.leaf ⟨((-4225, 3640, 6100), (-3944,
    -7105, 1508),
    (5908, -2140, 5369)), 4, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0222 : BasePool := (.leaf ⟨((3455, 6040, -4460), (7496,
    -2495, 2428), (428,
    -5060, -6521)), 4, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0223 : BasePool := (.node gPool6p78_pool78Part0221
    gPool6p78_pool78Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0224 : BasePool := (.leaf ⟨((5249, 6040, 2068), (232,
    2495,
    -7876),
    (-6380, 5060, 1415)), 4, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0225 : BasePool := (.leaf ⟨((-2345, -7840, 1160), (1312,
    809, 8120), (-7816,
    2488, 1015)), 4, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0226 : BasePool := (.node gPool6p78_pool78Part0224
    gPool6p78_pool78Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0227 : BasePool := (.node gPool6p78_pool78Part0223
    gPool6p78_pool78Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0228 : BasePool := (.leaf ⟨((-5897, -4504, -3640), (4904,
    -6647,
    280), (-3080, -1960, 7415)), 4, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0229 : BasePool := (.leaf ⟨((991, 7412, -3520), (-2260,
    3655, 7060),
    (7888, 116, 2465)), 4, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0230 : BasePool := (.node gPool6p78_pool78Part0228
    gPool6p78_pool78Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0231 : BasePool := (.leaf ⟨((5921, -4628, -3440), (5300,
    2425, 5860),
    (-2272, -6404, 4705)), 4, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0232 : BasePool := (.leaf ⟨((-4735, 4588, 4984), (-4820,
    1991, -6412),
    (-4760, -6580, 1535)), 4, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0233 : BasePool := (.node gPool6p78_pool78Part0231
    gPool6p78_pool78Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0234 : BasePool := (.node gPool6p78_pool78Part0230
    gPool6p78_pool78Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0235 : BasePool := (.node gPool6p78_pool78Part0227
    gPool6p78_pool78Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0236 : BasePool := (.leaf ⟨((6815, -1340, 4480),
    (4060, -2233, -6844), (2320, 7844, -1183)), 4, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0237 : BasePool := (.leaf ⟨((2135, -368, -7976),
    (-4720, 6601, -1568), (6440, 4960, 1495)), 4, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0238 : BasePool := (.node gPool6p78_pool78Part0236
    gPool6p78_pool78Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0239 : BasePool := (.leaf ⟨((1535, 140, 8120),
    (-6580, 4865, 1160), (-4760, -6680, 1015)), 1, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0240 : BasePool := (.leaf ⟨((7585, -2960, 1420), (1856,
    6815, 4292), (-2708, -3620, 6919)), 1, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0241 : BasePool := (.node gPool6p78_pool78Part0239
    gPool6p78_pool78Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0242 : BasePool := (.node gPool6p78_pool78Part0238
    gPool6p78_pool78Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0243 : BasePool := (.leaf ⟨((-2815, 7160,
    3020), (776, 3455, -7468), (-7732, -2260, -1849)), 1, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0244 : BasePool := (.leaf ⟨((-1849, 5660, 5732),
    (-6268, -4705, 2624), (5060, -3760, 5345)), 1, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0245 : BasePool := (.node gPool6p78_pool78Part0243
    gPool6p78_pool78Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0246 : BasePool := (.leaf ⟨((-1271, -872,
    -8120), (1960, 7945, -1160), (7928, -2104, -1015)), 1, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0247 : BasePool := (.leaf ⟨((7105, -3740, 1960),
    (1508, 5831, 5660), (-3944, -4508, 5695)), 1, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0248 : BasePool := (.node gPool6p78_pool78Part0246
    gPool6p78_pool78Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0249 : BasePool := (.node gPool6p78_pool78Part0245
    gPool6p78_pool78Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0250 : BasePool := (.node gPool6p78_pool78Part0242
    gPool6p78_pool78Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0251 : BasePool := (.node gPool6p78_pool78Part0235
    gPool6p78_pool78Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0252 : BasePool := (.node gPool6p78_pool78Part0220
    gPool6p78_pool78Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0253 : BasePool := (.node gPool6p78_pool78Part0189
    gPool6p78_pool78Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0254 : BasePool := (.node gPool6p78_pool78Part0126
    gPool6p78_pool78Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0255 : BasePool := (.leaf ⟨((-3935, 6220, 3760), (4820,
    -967, 6644), (5440, 5356, -3167)),
    1, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0256 : BasePool := (.leaf ⟨((-4735, -6280, 2540), (1000,
    -3713, -7316), (6700, -3884, 2887)), 1, 6,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0257 : BasePool := (.node gPool6p78_pool78Part0255
    gPool6p78_pool78Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0258 : BasePool := (.leaf ⟨((-6265, -5380, 340), (4100,
    -4417, 5656), (-3500, 4456, 6017)), 2,
    6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0259 : BasePool := (.leaf ⟨((3137, -2684, -7160), (316,
    -7687, 3020), (-7640, -1420, -2815)), 4, 1,
    20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0260 : BasePool := (.node gPool6p78_pool78Part0258
    gPool6p78_pool78Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0261 : BasePool := (.node gPool6p78_pool78Part0257
    gPool6p78_pool78Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0262 : BasePool := (.leaf ⟨((-7775, 140, -2800), (2156,
    5575, -5708), (1792, -6100,
    -5281)), 4, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0263 : BasePool := (.leaf ⟨((-3935, 6740, 2720), (-1460,
    2297, -7804), (-7120, -4196,
    97)), 4, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0264 : BasePool := (.node gPool6p78_pool78Part0262
    gPool6p78_pool78Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0265 : BasePool := (.leaf ⟨((6535, 3020, -4060), (4820,
    -1697, 6496), (1540, -7504,
    -3103)), 4, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0266 : BasePool := (.leaf ⟨((1601, 5432, 6020), (-1960,
    -5695, 5660), (7868, -2524, 185)),
    1, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0267 : BasePool := (.node gPool6p78_pool78Part0265
    gPool6p78_pool78Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0268 : BasePool := (.node gPool6p78_pool78Part0264
    gPool6p78_pool78Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0269 : BasePool := (.node gPool6p78_pool78Part0261
    gPool6p78_pool78Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0270 : BasePool := (.leaf ⟨((8191, -1100, 88), (-1012,
    -7225, 3884),
    (-440, -3860, -7295)), 1, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0271 : BasePool := (.leaf ⟨((-1289, 8152, 440), (4120,
    265,
    7160), (7048,
    1336, -4105)), 2, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0272 : BasePool := (.node gPool6p78_pool78Part0270
    gPool6p78_pool78Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0273 : BasePool := (.leaf ⟨((-6535, 1660, 4780), (1436,
    8095, -848), (-4852,
    160, -6689)), 4, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0274 : BasePool := (.leaf ⟨((-1485, 7050, -4050), (6450,
    -1485, -4950), (-4950,
    -4050, -5235)), 0, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0275 : BasePool := (.node gPool6p78_pool78Part0273
    gPool6p78_pool78Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0276 : BasePool := (.node gPool6p78_pool78Part0272
    gPool6p78_pool78Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0277 : BasePool := (.leaf ⟨((5729, -1072, -5860), (5440,
    4255,
    4540), (2428, -7004, 3655)), 1, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0278 : BasePool := (.leaf ⟨((-5191, 6380, -812), (-6412,
    -5215, 16),
    (-500, 640, 8225)), 2, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0279 : BasePool := (.node gPool6p78_pool78Part0277
    gPool6p78_pool78Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0280 : BasePool := (.leaf ⟨((-3335, -4988, 5684), (1820,
    -6559, -4688),
    (7340, -640, 3745)), 2, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0281 : BasePool := (.leaf ⟨((-4985, -6100, -2500), (3020,
    673, -7664), (5860,
    -5536, 1823)), 4, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0282 : BasePool := (.node gPool6p78_pool78Part0280
    gPool6p78_pool78Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0283 : BasePool := (.node gPool6p78_pool78Part0279
    gPool6p78_pool78Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0284 : BasePool := (.node gPool6p78_pool78Part0276
    gPool6p78_pool78Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0285 : BasePool := (.node gPool6p78_pool78Part0269
    gPool6p78_pool78Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0286 : BasePool := (.leaf ⟨((4255, 4960, -5060),
    (5440, 1495, 6040), (4540, -6440, -2495)), 1, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0287 : BasePool := (.leaf ⟨((-2233, -6844, 4060), (4756,
    2233, 6380), (-6380, 4060, 3335)), 2, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0288 : BasePool := (.node gPool6p78_pool78Part0286
    gPool6p78_pool78Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0289 : BasePool := (.leaf ⟨((545, -340, 8240), (-7412,
    -3641, 340), (3616, -7412, -545)), 1, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0290 : BasePool := (.leaf ⟨((4609, -3788, -5720), (1420,
    -6215,
    5260), (-6712, -3916, -2815)), 1, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0291 : BasePool := (.node gPool6p78_pool78Part0289
    gPool6p78_pool78Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0292 : BasePool := (.node gPool6p78_pool78Part0288
    gPool6p78_pool78Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0293 : BasePool := (.leaf ⟨((3415, 2440, -7120),
    (904, -7895, -2272), (-7472, 160, -3529)), 2, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0294 : BasePool := (.leaf ⟨((5945, 5740, -140), (812,
    -641, 8200), (5684, -5912, -1025)), 4, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0295 : BasePool := (.node gPool6p78_pool78Part0293
    gPool6p78_pool78Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0296 : BasePool := (.leaf ⟨((127, 8264, 20), (7864,
    -127, 2540), (2540, -20, -7865)), 4, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0297 : BasePool := (.leaf ⟨((-6089, 5552, -640), (-5200,
    -5975,
    -2360), (-2048, -1336, 7895)), 4, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0298 : BasePool := (.node gPool6p78_pool78Part0296
    gPool6p78_pool78Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0299 : BasePool := (.node gPool6p78_pool78Part0295
    gPool6p78_pool78Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0300 : BasePool := (.node gPool6p78_pool78Part0292
    gPool6p78_pool78Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0301 : BasePool := (.leaf ⟨((-4735, -680,
    -6740), (-1000, -8063, 1516), (-6700, 1684, 4537)), 4, 5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0302 : BasePool := (.leaf ⟨((5215, -4720,
    4340), (5120, 6433, 844), (-3860, 2156, 6983)), 4, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0303 : BasePool := (.node gPool6p78_pool78Part0301
    gPool6p78_pool78Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0304 : BasePool := (.leaf ⟨((-6535, 4780,
    1660), (20, -2687, 7816), (5060, 6184, 2113)), 4, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0305 : BasePool := (.leaf ⟨((2465, -6880, 3860),
    (-7888, -2209, 1100), (116, -4012, -7225)), 1, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0306 : BasePool := (.node gPool6p78_pool78Part0304
    gPool6p78_pool78Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0307 : BasePool := (.node gPool6p78_pool78Part0303
    gPool6p78_pool78Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0308 : BasePool := (.leaf ⟨((-479,
    1420, 8128), (-428, -8135, 1396), (8240, -340, 545)), 1, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0309 : BasePool := (.leaf ⟨((-7241, -2912,
    2720), (2720, -7735, -1040), (2912, -16, 7735)), 2, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0310 : BasePool := (.node gPool6p78_pool78Part0308
    gPool6p78_pool78Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0311 : BasePool := (.leaf ⟨((-4985,
    -1660, -6380), (3020, 6535, -4060), (5860, -4780, -3335)), 3, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0312 : BasePool := (.leaf ⟨((6049, -20,
    5632), (5132, -3385, -5524), (2320, 7540, -2465)), 1, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0313 : BasePool := (.node gPool6p78_pool78Part0311
    gPool6p78_pool78Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0314 : BasePool := (.node gPool6p78_pool78Part0310
    gPool6p78_pool78Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0315 : BasePool := (.node gPool6p78_pool78Part0307
    gPool6p78_pool78Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0316 : BasePool := (.node gPool6p78_pool78Part0300
    gPool6p78_pool78Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0317 : BasePool := (.node gPool6p78_pool78Part0285
    gPool6p78_pool78Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0318 : BasePool := (.leaf ⟨((193, -7160, -4124), (7400,
    1985, -3100), (3676, -3620, 6457)), 1, 3,
    2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0319 : BasePool := (.leaf ⟨((-185, -6740, 4780), (-916,
    -4735, -6712), (8212, -680, -641)), 1, 3, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0320 : BasePool := (.node gPool6p78_pool78Part0318
    gPool6p78_pool78Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0321 : BasePool := (.leaf ⟨((575, -5860, -5800), (7076,
    3335, -2668), (4232, -4780, 5249)), 1, 3, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0322 : BasePool := (.leaf ⟨((-505, -8140, 1340), (-596,
    1375, 8128), (-8228, 400, -671)), 1, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0323 : BasePool := (.node gPool6p78_pool78Part0321
    gPool6p78_pool78Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0324 : BasePool := (.node gPool6p78_pool78Part0320
    gPool6p78_pool78Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0325 : BasePool := (.leaf ⟨((-647, -7820, 2596), (6700,
    -2015, -4400), (4796, 1760, 6497)), 1, 3,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0326 : BasePool := (.leaf ⟨((-2617, 4556, 6380), (556,
    6817,
    -4640), (-7820, -1040, -2465)), 1, 4, 9,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0327 : BasePool := (.node gPool6p78_pool78Part0325
    gPool6p78_pool78Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0328 : BasePool := (.leaf ⟨((-3655, -2260, -7060),
    (-7412,
    991, 3520), (-116, 7888, -2465)), 1, 4,
    18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0329 : BasePool := (.leaf ⟨((1375, -6752, 4564), (-4400,
    -4511, -5348), (6860, -1540, -4345)), 1, 5, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0330 : BasePool := (.node gPool6p78_pool78Part0328
    gPool6p78_pool78Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0331 : BasePool := (.node gPool6p78_pool78Part0327
    gPool6p78_pool78Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0332 : BasePool := (.node gPool6p78_pool78Part0324
    gPool6p78_pool78Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0333 : BasePool := (.leaf ⟨((-4865, 4120, 5260), (-1160,
    5887, -5684), (-6580,
    -4084, -2887)), 1, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0334 : BasePool := (.leaf ⟨((3625, -5216, -5288), (-4640,
    -6185, 2920), (-5800,
    1688, -5641)), 1, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0335 : BasePool := (.node gPool6p78_pool78Part0333
    gPool6p78_pool78Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0336 : BasePool := (.leaf ⟨((1505, 7472, -3196), (7840,
    -479, 2572), (2140,
    -3500, -7175)), 1, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0337 : BasePool := (.leaf ⟨((-2015, 7540, -2720), (6100,
    -377, -5564), (-5200,
    -3364, -5473)), 1, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0338 : BasePool := (.node gPool6p78_pool78Part0336
    gPool6p78_pool78Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0339 : BasePool := (.node gPool6p78_pool78Part0335
    gPool6p78_pool78Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0340 : BasePool := (.leaf ⟨((2465, -7216, 3188), (-4640,
    1375,
    6700), (-6380, -3788, -3641)), 1, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0341 : BasePool := (.leaf ⟨((-7225, -4012, 116), (1100,
    -2209,
    -7888), (3860, -6880, 2465)), 1, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0342 : BasePool := (.node gPool6p78_pool78Part0340
    gPool6p78_pool78Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0343 : BasePool := (.leaf ⟨((2135, 6440, -4720), (-1880,
    -4343, -6776), (-7760, 2824, 343)), 1, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0344 : BasePool := (.leaf ⟨((1193, 2960, 7624), (7120,
    3415,
    -2440), (-4024, 6920, -2057)), 2, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0345 : BasePool := (.node gPool6p78_pool78Part0343
    gPool6p78_pool78Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0346 : BasePool := (.node gPool6p78_pool78Part0342
    gPool6p78_pool78Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0347 : BasePool := (.node gPool6p78_pool78Part0339
    gPool6p78_pool78Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0348 : BasePool := (.node gPool6p78_pool78Part0332
    gPool6p78_pool78Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0349 : BasePool := (.leaf ⟨((-4735,
    5960, 3220), (-1736, -4865, 6452), (6548, 3020, 4039)), 2, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0350 : BasePool := (.leaf ⟨((2951, -7420,
    -2132), (4732, -65, 6776), (-6100, -3640, 4225)), 2, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0351 : BasePool := (.node gPool6p78_pool78Part0349
    gPool6p78_pool78Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0352 : BasePool := (.leaf ⟨((-575,
    -7640, -3100), (4904, -2815, 6028), (-6628, -1420, 4729)), 2, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0353 : BasePool := (.leaf ⟨((-343,
    -8176, -1160), (-976, 1193, -8120), (8200, -200, -1015)), 2, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0354 : BasePool := (.node gPool6p78_pool78Part0352
    gPool6p78_pool78Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0355 : BasePool := (.node gPool6p78_pool78Part0351
    gPool6p78_pool78Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0356 : BasePool := (.leaf ⟨((-4105, -3160, -6440),
    (-5992,
    -2569, 5080), (-3944, 7192, -1015)), 2, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0357 : BasePool := (.leaf ⟨((377, -8236, 580), (-2764,
    -673,
    -7760), (7780, 160, -2785)), 2, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0358 : BasePool := (.node gPool6p78_pool78Part0356
    gPool6p78_pool78Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0359 : BasePool := (.leaf ⟨((-1535, -8120, 140), (2408,
    -319, 7900), (-7756, 1508, 2425)), 2, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0360 : BasePool := (.leaf ⟨((3713,
    7316, 1000), (-3884, 2887, -6700), (-6280, 2540, 4735)), 2, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0361 : BasePool := (.node gPool6p78_pool78Part0359
    gPool6p78_pool78Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0362 : BasePool := (.node gPool6p78_pool78Part0358
    gPool6p78_pool78Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0363 : BasePool := (.node gPool6p78_pool78Part0355
    gPool6p78_pool78Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0364 : BasePool := (.leaf ⟨((-8095, -868, -1424), (1540,
    -6599, -4732), (-640, -4900, 6625)), 2, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0365 : BasePool := (.leaf ⟨((185, -7228, -4004), (-1820,
    3871, -7072), (8060, 1040, -1505)), 2, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0366 : BasePool := (.node gPool6p78_pool78Part0364
    gPool6p78_pool78Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0367 : BasePool := (.leaf ⟨((6185, 3416, 4288), (-1960,
    7415, -3080), (-5120, 1288, 6359)), 2, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0368 : BasePool := (.leaf ⟨((-2825, 7336, 2552), (-7640,
    -2135, -2320), (-1400, -3152, 7511)), 2, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0369 : BasePool := (.node gPool6p78_pool78Part0367
    gPool6p78_pool78Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0370 : BasePool := (.node gPool6p78_pool78Part0366
    gPool6p78_pool78Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0371 : BasePool := (.leaf ⟨((-3905, 7228, -904), (1340,
    1721, 7972), (7160, 3620, -1985)), 2, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0372 : BasePool := (.leaf ⟨((-3655, 7412, -116), (-2260,
    -991, 7888), (7060, 3520, 2465)), 2, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0373 : BasePool := (.node gPool6p78_pool78Part0371
    gPool6p78_pool78Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0374 : BasePool := (.leaf ⟨((2785, 6940, -3520), (-3140,
    4423, 6236), (7120, -764, 4127)), 2, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0375 : BasePool := (.leaf ⟨((833, 6856, -4540), (3544,
    -4417, -6020), (-7420, -1340, -3385)), 3, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0376 : BasePool := (.node gPool6p78_pool78Part0374
    gPool6p78_pool78Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0377 : BasePool := (.node gPool6p78_pool78Part0373
    gPool6p78_pool78Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0378 : BasePool := (.node gPool6p78_pool78Part0370
    gPool6p78_pool78Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0379 : BasePool := (.node gPool6p78_pool78Part0363
    gPool6p78_pool78Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0380 : BasePool := (.node gPool6p78_pool78Part0348
    gPool6p78_pool78Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0381 : BasePool := (.node gPool6p78_pool78Part0317
    gPool6p78_pool78Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0382 : BasePool := (.leaf ⟨((-2881, 7108, 3080), (1540,
    -2695, 7660), (7592,
    3244, -385)), 3, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0383 : BasePool := (.leaf ⟨((-7687, -2684, -1420), (316,
    3137, -7640), (3020, -7160,
    -2815)), 3, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0384 : BasePool := (.node gPool6p78_pool78Part0382
    gPool6p78_pool78Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0385 : BasePool := (.leaf ⟨((2057, -7976, 680), (-6376,
    -2057, -4840), (4840, 680,
    -6665)), 3, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0386 : BasePool := (.leaf ⟨((2785, 5120, 5860), (6320,
    2143,
    -4876), (-4540, 6124,
    -3193)), 3, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0387 : BasePool := (.node gPool6p78_pool78Part0385
    gPool6p78_pool78Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0388 : BasePool := (.node gPool6p78_pool78Part0384
    gPool6p78_pool78Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0389 : BasePool := (.leaf ⟨((3385, 6740, -3380), (20,
    -3713,
    -7384),
    (-7540, 3016, -1537)), 3, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0390 : BasePool := (.leaf ⟨((-6185, -2920, -4640), (5480,
    -3497, -5104),
    (-160, -6896, 4553)), 3, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0391 : BasePool := (.node gPool6p78_pool78Part0389
    gPool6p78_pool78Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0392 : BasePool := (.leaf ⟨((5879, 2440, 5272), (-1928,
    7895, -1504),
    (-5480, -160, 6185)), 4, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0393 : BasePool := (.leaf ⟨((1697, 5200, 6196), (-8000,
    2015, 500), (-1196,
    -6100, 5447)), 4, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0394 : BasePool := (.node gPool6p78_pool78Part0392
    gPool6p78_pool78Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0395 : BasePool := (.node gPool6p78_pool78Part0391
    gPool6p78_pool78Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0396 : BasePool := (.node gPool6p78_pool78Part0388
    gPool6p78_pool78Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0397 : BasePool := (.leaf ⟨((-2465, 7820, 1040), (2668,
    -199, 7820), (7424, 2668, -2465)), 4, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0398 : BasePool := (.leaf ⟨((-1697, -7504, 3020), (6496,
    -3103,
    -4060), (4820, 1540, 6535)), 4, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0399 : BasePool := (.node gPool6p78_pool78Part0397
    gPool6p78_pool78Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0400 : BasePool := (.leaf ⟨((-809, -2488, -7840), (-8120,
    -1015, 1160), (-1312, 7816, -2345)), 4, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0401 : BasePool := (.leaf ⟨((-5215, -5120, -3860), (4720,
    -6433, 2156), (-4340, -844, 6983)), 4, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0402 : BasePool := (.node gPool6p78_pool78Part0400
    gPool6p78_pool78Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0403 : BasePool := (.node gPool6p78_pool78Part0399
    gPool6p78_pool78Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0404 : BasePool := (.leaf ⟨((1025, -4808,
    -6644), (1000, 6719, -4708), (8140, -220, 1415)), 4, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0405 : BasePool := (.leaf ⟨((-6815, -2320,
    -4060), (1120, -7777, 2564), (-4540, 1564, 6727)), 4, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0406 : BasePool := (.node gPool6p78_pool78Part0404
    gPool6p78_pool78Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0407 : BasePool := (.leaf ⟨((4865, 6580,
    -1160), (-5260, 2887, -5684), (-4120, 4084, 5887)), 4, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0408 : BasePool := (.leaf ⟨((3625, 5216, 5288),
    (4640, -6185, 2920), (5800, 1688, -5641)), 4, 5, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0409 : BasePool := (.node gPool6p78_pool78Part0407
    gPool6p78_pool78Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0410 : BasePool := (.node gPool6p78_pool78Part0406
    gPool6p78_pool78Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0411 : BasePool := (.node gPool6p78_pool78Part0403
    gPool6p78_pool78Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0412 : BasePool := (.node gPool6p78_pool78Part0396
    gPool6p78_pool78Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0413 : BasePool := (.leaf ⟨((-7585, -1856, -2708), (2960,
    -6815, -3620), (-1420, -4292, 6919)), 4, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0414 : BasePool := (.leaf ⟨((-1015, -6440, 5080), (-5800,
    4183, 4144), (-5800, -3056, -5033)), 4, 5, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0415 : BasePool := (.node gPool6p78_pool78Part0413
    gPool6p78_pool78Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0416 : BasePool := (.leaf ⟨((6185, 2176, 5032), (5440,
    -1495, -6040), (-680, 7832, -2551)), 4, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0417 : BasePool := (.leaf ⟨((-7945, -2264, -248), (-1960,
    7255, -3440), (1160, -3248, -7511)), 4, 6, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0418 : BasePool := (.node gPool6p78_pool78Part0416
    gPool6p78_pool78Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0419 : BasePool := (.node gPool6p78_pool78Part0415
    gPool6p78_pool78Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0420 : BasePool := (.leaf ⟨((-1975, 6976, -3968), (-7360,
    55, 3760), (3200, 4432, 6199)), 4, 6, 9,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0421 : BasePool := (.leaf ⟨((385, -7660, 3080), (-6380,
    -2233, -4756), (5240, -2156, -6017)), 4, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0422 : BasePool := (.node gPool6p78_pool78Part0420
    gPool6p78_pool78Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0423 : BasePool := (.leaf ⟨((7295, 2824, 2668), (-3160,
    7615, 580), (-2260, -1532, 7801)), 4, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0424 : BasePool := (.leaf ⟨((377, 3140, 7636), (-580,
    -7615,
    3160), (8236, -680, -127)), 2, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0425 : BasePool := (.node gPool6p78_pool78Part0423
    gPool6p78_pool78Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0426 : BasePool := (.node gPool6p78_pool78Part0422
    gPool6p78_pool78Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0427 : BasePool := (.node gPool6p78_pool78Part0419
    gPool6p78_pool78Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0428 : BasePool := (.leaf ⟨((4705, 5660, 3760), (6268,
    -1849, -5060), (-2624, 5732, -5345)), 3, 4,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0429 : BasePool := (.leaf ⟨((6919, -2300, -3892), (-4508,
    -2975, -6256), (340, 7360, -3745)), 2, 3, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0430 : BasePool := (.node gPool6p78_pool78Part0428
    gPool6p78_pool78Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0431 : BasePool := (.leaf ⟨((-65, -8260, 280), (7420, 65,
    3640), (-3640, 280, 7415)), 3, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0432 : BasePool := (.leaf ⟨((-2349, -4518, 6510), (-7482,
    3501, -270), (-2610, -5970, -5085)), 0, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0433 : BasePool := (.node gPool6p78_pool78Part0431
    gPool6p78_pool78Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0434 : BasePool := (.node gPool6p78_pool78Part0430
    gPool6p78_pool78Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0435 : BasePool := (.leaf ⟨((-2401, -800, -7868), (-368,
    8225, -724), (7900, 140, -2425)), 4, 2, 9,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0436 : BasePool := (.leaf ⟨((2495, -6040, -5060), (-6440,
    1495, -4960), (4540, 5440, -4255)), 2, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0437 : BasePool := (.node gPool6p78_pool78Part0435
    gPool6p78_pool78Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0438 : BasePool := (.leaf ⟨((4705, -5860, -3440), (-5660,
    -5695, 1960), (-3760, 1240, -7255)), 3, 0, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0439 : BasePool := (.leaf ⟨((5235, -4050, -4950), (-270,
    -6531, 5058), (-6390, -3042, -4269)), 0, 6, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0440 : BasePool := (.node gPool6p78_pool78Part0438
    gPool6p78_pool78Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0441 : BasePool := (.node gPool6p78_pool78Part0437
    gPool6p78_pool78Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0442 : BasePool := (.node gPool6p78_pool78Part0434
    gPool6p78_pool78Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0443 : BasePool := (.node gPool6p78_pool78Part0427
    gPool6p78_pool78Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0444 : BasePool := (.node gPool6p78_pool78Part0412
    gPool6p78_pool78Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0445 : BasePool := (.leaf ⟨((-2689, -6280, -4652),
    (-6152,
    4735,
    -2836), (4820, 2540, -6215)), 2, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0446 : BasePool := (.leaf ⟨((2881, 1540, 7592), (-7108,
    -2695, 3244),
    (3080, -7660, 385)), 2, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0447 : BasePool := (.node gPool6p78_pool78Part0445
    gPool6p78_pool78Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0448 : BasePool := (.leaf ⟨((-4039, 6452, 3220), (3020,
    4865, -5960),
    (-6548, -1736, -4735)), 2, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0449 : BasePool := (.leaf ⟨((-6215, 3916, 3788), (5260,
    2815, 5720), (1420,
    6712, -4609)), 2, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0450 : BasePool := (.node gPool6p78_pool78Part0448
    gPool6p78_pool78Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0451 : BasePool := (.node gPool6p78_pool78Part0447
    gPool6p78_pool78Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0452 : BasePool := (.leaf ⟨((505, 7732, 2876), (8140, 1,
    -1432),
    (-1340, 2920, -7615)), 2, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0453 : BasePool := (.leaf ⟨((3905, -6532, -3224), (-5060,
    199, -6532),
    (5240, 5060, -3905)), 2, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0454 : BasePool := (.node gPool6p78_pool78Part0452
    gPool6p78_pool78Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0455 : BasePool := (.leaf ⟨((5641, -88, 6040), (1240,
    8105,
    -1040),
    (-5912, 1616, 5545)), 3, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0456 : BasePool := (.leaf ⟨((2335, 6980, 3760), (-3940,
    4423, -5764), (-6880,
    -164, 4577)), 3, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0457 : BasePool := (.node gPool6p78_pool78Part0455
    gPool6p78_pool78Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0458 : BasePool := (.node gPool6p78_pool78Part0454
    gPool6p78_pool78Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0459 : BasePool := (.node gPool6p78_pool78Part0451
    gPool6p78_pool78Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0460 : BasePool := (.leaf ⟨((-6727, -2564, 4060), (1564,
    -7777, -2320), (4540, -1120, 6815)), 4, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0461 : BasePool := (.leaf ⟨((-5975, 5576, 1232), (3640,
    2345,
    7040), (4400, 5632, -4151)), 4, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0462 : BasePool := (.node gPool6p78_pool78Part0460
    gPool6p78_pool78Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0463 : BasePool := (.leaf ⟨((6185, 4480, 3160), (-5120,
    3017,
    5744), (1960, -6256, 5033)), 4, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0464 : BasePool := (.leaf ⟨((-185, -7540, 3380), (-1820,
    3335, 7340),
    (-8060, -580, -1735)), 4, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0465 : BasePool := (.node gPool6p78_pool78Part0463
    gPool6p78_pool78Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0466 : BasePool := (.node gPool6p78_pool78Part0462
    gPool6p78_pool78Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0467 : BasePool := (.leaf ⟨((-6045, -4698, 3114), (-3510,
    -435, -7470), (4410, -6786, -1677)), 0, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0468 : BasePool := (.leaf ⟨((5281, -2800, 5708), (-1792,
    -7775, -2156), (6100, 140, -5575)), 4, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0469 : BasePool := (.node gPool6p78_pool78Part0467
    gPool6p78_pool78Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0470 : BasePool := (.leaf ⟨((3679, 2320, 7028), (4672,
    -6815, -196), (5740, 4060, -4345)), 2, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0471 : BasePool := (.leaf ⟨((1375, -1616, 7988), (-4640,
    -6815,
    -580), (6700, -4388, -2041)), 2, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0472 : BasePool := (.node gPool6p78_pool78Part0470
    gPool6p78_pool78Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0473 : BasePool := (.node gPool6p78_pool78Part0469
    gPool6p78_pool78Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0474 : BasePool := (.node gPool6p78_pool78Part0466
    gPool6p78_pool78Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0475 : BasePool := (.node gPool6p78_pool78Part0459
    gPool6p78_pool78Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0476 : BasePool := (.leaf ⟨((-1145,
    860, -8140), (-2948, -7711, -400), (-7636, 2848, 1375)), 4, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0477 : BasePool := (.leaf ⟨((-3325, -6650,
    -3610), (-1862, 4541, -6650), (7334, -1862, -3325)), 3, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0478 : BasePool := (.node gPool6p78_pool78Part0476
    gPool6p78_pool78Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0479 : BasePool := (.leaf ⟨((4735,
    6700, -1000), (-6740, 4537, -1516), (-680, 1684, 8063)), 2, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0480 : BasePool := (.leaf ⟨((6665, -4280,
    -2360), (2360, 6313, -4784), (4280, 3184, 6313)), 4, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0481 : BasePool := (.node gPool6p78_pool78Part0479
    gPool6p78_pool78Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0482 : BasePool := (.node gPool6p78_pool78Part0478
    gPool6p78_pool78Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0483 : BasePool := (.leaf ⟨((-4995, 2562, 6066), (-6210,
    -4365, -3270), (2190, -6534, 4563)), 0, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0484 : BasePool := (.leaf ⟨((-7465, 1760, 3080), (-2464,
    -7735, -1552), (2552, -2320, 7511)), 1, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0485 : BasePool := (.node gPool6p78_pool78Part0483
    gPool6p78_pool78Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0486 : BasePool := (.leaf ⟨((-3961, 1700, 7052), (-3452,
    6625, -3536), (-6380, -4640, -2465)), 1, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0487 : BasePool := (.leaf ⟨((-5153, -4820, -4304), (1420,
    -6215, 5260), (-6304, 2540, 4703)), 1, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0488 : BasePool := (.node gPool6p78_pool78Part0486
    gPool6p78_pool78Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0489 : BasePool := (.node gPool6p78_pool78Part0485
    gPool6p78_pool78Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0490 : BasePool := (.node gPool6p78_pool78Part0482
    gPool6p78_pool78Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0491 : BasePool := (.leaf ⟨((-3905, -7160, -1340),
    (-7192,
    4031, -580), (1156, 892, -8135)),
    1, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0492 : BasePool := (.leaf ⟨((1985, 1400, -7900), (6920,
    -4417, 956), (-4060, -6844, -2233)), 1, 6,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0493 : BasePool := (.node gPool6p78_pool78Part0491
    gPool6p78_pool78Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0494 : BasePool := (.leaf ⟨((-4735, -6712, 916), (-680,
    -641, -8212), (6740, -4780, -185)), 2, 6,
    6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0495 : BasePool := (.leaf ⟨((-6215, 1420, -5260), (4820,
    5153, -4304), (2540, -6304, -4703)), 2, 6, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0496 : BasePool := (.node gPool6p78_pool78Part0494
    gPool6p78_pool78Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0497 : BasePool := (.node gPool6p78_pool78Part0493
    gPool6p78_pool78Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0498 : BasePool := (.leaf ⟨((-2233, -1340, -7844), (4060,
    6815, -2320), (6844, -4480,
    -1183)), 4, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0499 : BasePool := (.leaf ⟨((-7265, -80, 3940), (-3760,
    2615, -6880), (-1180, -7840,
    -2335)), 1, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0500 : BasePool := (.node gPool6p78_pool78Part0498
    gPool6p78_pool78Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0501 : BasePool := (.leaf ⟨((-991, -2260, -7888), (7412,
    -3655, 116), (-3520,
    -7060, 2465)), 1, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0502 : BasePool := (.leaf ⟨((-6815, -2320, 4060), (-4480,
    1183, -6844), (1340, -7844,
    -2233)), 3, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0503 : BasePool := (.node gPool6p78_pool78Part0501
    gPool6p78_pool78Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0504 : BasePool := (.node gPool6p78_pool78Part0500
    gPool6p78_pool78Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0505 : BasePool := (.node gPool6p78_pool78Part0497
    gPool6p78_pool78Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0506 : BasePool := (.node gPool6p78_pool78Part0490
    gPool6p78_pool78Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0507 : BasePool := (.node gPool6p78_pool78Part0475
    gPool6p78_pool78Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0508 : BasePool := (.node gPool6p78_pool78Part0444
    gPool6p78_pool78Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0509 : BasePool := (.node gPool6p78_pool78Part0381
    gPool6p78_pool78Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p78_pool78Part0510 : BasePool := (.node gPool6p78_pool78Part0254
    gPool6p78_pool78Part0509)

/-- Generated certificate root. -/
noncomputable def pool78 : BasePool := gPool6p78_pool78Part0510

theorem pool78_ok : poolValid 19 29 dirs19 dirs29 pool78 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
