/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p67 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool67` for the quad geo pool6p67 case. -/
noncomputable abbrev gPool6p67_pool67_part_0000 : BasePool := (.leaf ⟨((-6905, -3364, -3052),
    (-1340,
    6815, -4480), (4340, -3248, -6239)), 4, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0001 : BasePool := (.leaf ⟨((-1735, -7340, -3380), (6100,
    -3457, 4376), (-5300, -1576, 6143)), 4, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0002 : BasePool := (.node gPool6p67_pool67_part_0000
    gPool6p67_pool67_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0003 : BasePool := (.leaf ⟨((4295, 4348, -5564),
    (5860, 1439, 5648), (3940, -6880, -2335)), 4, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0004 : BasePool := (.leaf ⟨((7105, 3944, 1508), (1960,
    -5695, 5660), (3740, -4508, -5831)), 4, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0005 : BasePool := (.node gPool6p67_pool67_part_0003
    gPool6p67_pool67_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0006 : BasePool := (.node gPool6p67_pool67_part_0002
    gPool6p67_pool67_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0007 : BasePool := (.leaf ⟨((-1245, 7290,
    -3690), (8154, 1347, -90), (522, -3654, -7395)), 0, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0008 : BasePool := (.leaf ⟨((-7615, -2920, 1340),
    (-1432, -1, -8140), (2876, -7732, -505)), 1, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0009 : BasePool := (.node gPool6p67_pool67_part_0007
    gPool6p67_pool67_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0010 : BasePool := (.leaf ⟨((5831, 5660, 1508),
    (4508, -5695, 3944), (3740, -1960, -7105)), 1, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0011 : BasePool := (.leaf ⟨((-7265, 2428, -3104), (1180,
    -4871, -6572), (-3760, -6220, 3935)), 1, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0012 : BasePool := (.node gPool6p67_pool67_part_0010
    gPool6p67_pool67_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0013 : BasePool := (.node gPool6p67_pool67_part_0009
    gPool6p67_pool67_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0014 : BasePool := (.node gPool6p67_pool67_part_0006
    gPool6p67_pool67_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0015 : BasePool := (.leaf ⟨((-6815,
    580, -4640), (3620, -4537, -5884), (-2960, -6884, 3487)), 1, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0016 : BasePool := (.leaf ⟨((-3415,
    -2320, -7160), (-7312, -841, 3760), (-1784, 7888, -1705)), 2, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0017 : BasePool := (.node gPool6p67_pool67_part_0015
    gPool6p67_pool67_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0018 : BasePool := (.leaf ⟨((8095, 1540, -640), (1124,
    -2695, 7732), (1232, -7660, -2849)), 2, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0019 : BasePool := (.leaf ⟨((265,
    -5960, 5720), (-3256, -5335, -5408), (7592, -2080, -2519)), 2, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0020 : BasePool := (.node gPool6p67_pool67_part_0018
    gPool6p67_pool67_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0021 : BasePool := (.node gPool6p67_pool67_part_0017
    gPool6p67_pool67_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0022 : BasePool := (.leaf ⟨((-5951, 2020, -5368), (-2332,
    6215, 4924), (5240, 5060, -3905)), 2, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0023 : BasePool := (.leaf ⟨((3463, 4900, 5684), (-4900,
    -3265, 5800), (5684, -5800, 1537)), 2, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0024 : BasePool := (.node gPool6p67_pool67_part_0022
    gPool6p67_pool67_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0025 : BasePool := (.leaf ⟨((-2615, 7504, -2272), (-7760,
    -2135, 1880), (1120, 2728, 7721)), 2, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0026 : BasePool := (.leaf ⟨((-4295, -5860, 3940), (4124,
    -5825, -4168), (5732, -200, 5951)), 3, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0027 : BasePool := (.node gPool6p67_pool67_part_0025
    gPool6p67_pool67_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0028 : BasePool := (.node gPool6p67_pool67_part_0024
    gPool6p67_pool67_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0029 : BasePool := (.node gPool6p67_pool67_part_0021
    gPool6p67_pool67_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0030 : BasePool := (.node gPool6p67_pool67_part_0014
    gPool6p67_pool67_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0031 : BasePool := (.leaf ⟨((-3625, -7400, 640), (7192,
    -3319, 2360), (-1856, 1592,
    7895)), 4, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0032 : BasePool := (.leaf ⟨((2785, 1760, 7580), (7664,
    -2015, -2348), (1348, 7820,
    -2311)), 4, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0033 : BasePool := (.node gPool6p67_pool67_part_0031
    gPool6p67_pool67_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0034 : BasePool := (.leaf ⟨((2825, -2360, -7400), (5704,
    5975, 272), (5272,
    -5200, 3671)), 4, 2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0035 : BasePool := (.leaf ⟨((7841, -80, -2612), (1312,
    7265,
    3716), (2260, -3940,
    6905)), 4, 2, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0036 : BasePool := (.node gPool6p67_pool67_part_0034
    gPool6p67_pool67_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0037 : BasePool := (.node gPool6p67_pool67_part_0033
    gPool6p67_pool67_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0038 : BasePool := (.leaf ⟨((319, 7192, 4060), (-8120,
    1015,
    -1160),
    (-1508, -3944, 7105)), 1, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0039 : BasePool := (.leaf ⟨((2345, 1160, -7840), (3448,
    -7511, -80), (-7136,
    -3248, -2615)), 1, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0040 : BasePool := (.node gPool6p67_pool67_part_0038
    gPool6p67_pool67_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0041 : BasePool := (.leaf ⟨((1505, -8068, -976), (2140,
    1351, -7868),
    (7840, 1180, 2335)), 1, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0042 : BasePool := (.leaf ⟨((-6185, 5464, 448), (-3160,
    -4105, 6440), (4480,
    4648, 5161)), 1, 6, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0043 : BasePool := (.node gPool6p67_pool67_part_0041
    gPool6p67_pool67_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0044 : BasePool := (.node gPool6p67_pool67_part_0040
    gPool6p67_pool67_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0045 : BasePool := (.node gPool6p67_pool67_part_0037
    gPool6p67_pool67_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0046 : BasePool := (.leaf ⟨((-3455, 4840, -5740), (56,
    6335,
    5308), (7508, 2180, -2681)), 2, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0047 : BasePool := (.leaf ⟨((-5153, 1420, -6304), (4820,
    6215, -2540),
    (4304, -5260, -4703)), 2, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0048 : BasePool := (.node gPool6p67_pool67_part_0046
    gPool6p67_pool67_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0049 : BasePool := (.leaf ⟨((-7175, 4100, 140), (388,
    959,
    -8200),
    (-4084, -7112, -1025)), 4, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0050 : BasePool := (.leaf ⟨((6185, -5120, 1960), (-160,
    2785, 7780),
    (-5480, -5860, 1985)), 4, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0051 : BasePool := (.node gPool6p67_pool67_part_0049
    gPool6p67_pool67_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0052 : BasePool := (.node gPool6p67_pool67_part_0048
    gPool6p67_pool67_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0053 : BasePool := (.leaf ⟨((2349, 4518, 6510), (-7482,
    3501, 270), (-2610, -5970, 5085)), 0, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0054 : BasePool := (.leaf ⟨((1975, -3200, 7360), (-7808,
    -2519,
    1000), (1856, -7192, -3625)), 1, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0055 : BasePool := (.node gPool6p67_pool67_part_0053
    gPool6p67_pool67_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0056 : BasePool := (.leaf ⟨((-263, 1540, 8116), (-8260,
    65,
    -280), (-116, -8120, 1537)), 1, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0057 : BasePool := (.leaf ⟨((-2551, 680, 7832), (-5032,
    6185, -2176),
    (-6040, -5440, -1495)), 1, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0058 : BasePool := (.node gPool6p67_pool67_part_0056
    gPool6p67_pool67_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0059 : BasePool := (.node gPool6p67_pool67_part_0055
    gPool6p67_pool67_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0060 : BasePool := (.node gPool6p67_pool67_part_0052
    gPool6p67_pool67_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0061 : BasePool := (.node gPool6p67_pool67_part_0045
    gPool6p67_pool67_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0062 : BasePool := (.node gPool6p67_pool67_part_0030
    gPool6p67_pool67_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0063 : BasePool := (.leaf ⟨((-385,
    3080, 7660), (7592, -2881, 1540), (3244, 7108, -2695)), 2, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0064 : BasePool := (.leaf ⟨((5975, -2360,
    -5200), (5704, 2825, 5272), (272, -7400, 3671)), 3, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0065 : BasePool := (.node gPool6p67_pool67_part_0063
    gPool6p67_pool67_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0066 : BasePool := (.leaf ⟨((6185, -2720,
    -4760), (-3808, 3031, -6680), (3944, 7192, 1015)), 4, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0067 : BasePool := (.leaf ⟨((-6919, -4292, 1420),
    (3620, -6815, -2960), (2708, -1856, 7585)), 4, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0068 : BasePool := (.node gPool6p67_pool67_part_0066
    gPool6p67_pool67_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0069 : BasePool := (.node gPool6p67_pool67_part_0065
    gPool6p67_pool67_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0070 : BasePool := (.leaf ⟨((3361,
    6752, 3380), (3760, -4705, 5660), (6548, -764, -4985)), 4, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0071 : BasePool := (.leaf ⟨((-2849, 1232,
    -7660), (-640, 8095, 1540), (7732, 1124, -2695)), 4, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0072 : BasePool := (.node gPool6p67_pool67_part_0070
    gPool6p67_pool67_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0073 : BasePool := (.leaf ⟨((-575, 7064,
    -4252), (2360, 4225, 6700), (7900, -748, -2311)), 4, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0074 : BasePool := (.leaf ⟨((4985, -692, 6556),
    (-4780, 5281, 4192), (-4540, -6320, 2785)), 4, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0075 : BasePool := (.node gPool6p67_pool67_part_0073
    gPool6p67_pool67_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0076 : BasePool := (.node gPool6p67_pool67_part_0072
    gPool6p67_pool67_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0077 : BasePool := (.node gPool6p67_pool67_part_0069
    gPool6p67_pool67_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0078 : BasePool := (.leaf ⟨((265, -8152, 1336), (4120,
    1289,
    7048), (-7160, 440, 4105)), 3, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0079 : BasePool := (.leaf ⟨((1805,
    -5510, -5890), (3002, 6061, -4750), (7486, -1102, 3325)), 3, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0080 : BasePool := (.node gPool6p67_pool67_part_0078
    gPool6p67_pool67_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0081 : BasePool := (.leaf ⟨((5795,
    5662, 1634), (5890, -5491, -1862), (-190, 2470, -7885)), 3, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0082 : BasePool := (.leaf ⟨((-4365, 5970,
    -3690), (-3006, -5517, -5370), (-6342, -1494, 5085)), 0, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0083 : BasePool := (.node gPool6p67_pool67_part_0081
    gPool6p67_pool67_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0084 : BasePool := (.node gPool6p67_pool67_part_0080
    gPool6p67_pool67_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0085 : BasePool := (.leaf ⟨((4319, -308, 7040), (6380,
    -3335, -4060), (2992, 7556, -1505)), 3, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0086 : BasePool := (.leaf ⟨((-3415, -2960, -6920),
    (-7120,
    -1193, 4024), (-2440, 7624, -2057)), 4, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0087 : BasePool := (.node gPool6p67_pool67_part_0085
    gPool6p67_pool67_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0088 : BasePool := (.leaf ⟨((-6185, 5440, -680), (-2176,
    -1495, 7832), (5032, 6040, 2551)), 1, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0089 : BasePool := (.leaf ⟨((-3415, -6520, 3760), (-4232,
    -1751, -6880), (6224, -4768, -2615)), 2, 1, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0090 : BasePool := (.node gPool6p67_pool67_part_0088
    gPool6p67_pool67_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0091 : BasePool := (.node gPool6p67_pool67_part_0087
    gPool6p67_pool67_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0092 : BasePool := (.node gPool6p67_pool67_part_0084
    gPool6p67_pool67_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0093 : BasePool := (.node gPool6p67_pool67_part_0077
    gPool6p67_pool67_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0094 : BasePool := (.leaf ⟨((4871, 2428, -6220), (1180,
    7265, 3760), (6572, -3104,
    3935)), 3, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0095 : BasePool := (.leaf ⟨((-2465, 116, 7888), (-7540,
    -2465, -2320), (2320, -7888, 841)),
    3, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0096 : BasePool := (.node gPool6p67_pool67_part_0094
    gPool6p67_pool67_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0097 : BasePool := (.leaf ⟨((3335, 7540, -580), (580,
    377,
    8236), (7540, -3364, -377)), 3,
    5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0098 : BasePool := (.leaf ⟨((3335, -7540, 580), (-580,
    377,
    8236), (-7540, -3364, -377)), 2, 5, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0099 : BasePool := (.node gPool6p67_pool67_part_0097
    gPool6p67_pool67_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0100 : BasePool := (.node gPool6p67_pool67_part_0096
    gPool6p67_pool67_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0101 : BasePool := (.leaf ⟨((-2465, -116, -7888), (7540,
    -2465, -2320), (-2320, -7888, 841)),
    2, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0102 : BasePool := (.leaf ⟨((-545, -3760, 7340), (8240,
    55,
    640), (-340, 7360, 3745)), 4, 0, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0103 : BasePool := (.node gPool6p67_pool67_part_0101
    gPool6p67_pool67_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0104 : BasePool := (.leaf ⟨((-5085, 5970, 2610), (270,
    3501,
    -7482), (-6510, -4518, -2349)), 0, 5,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0105 : BasePool := (.leaf ⟨((-3625, 4640, -5800), (-7360,
    -1375, 3500), (1000, 6700, 4735)), 1, 0, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0106 : BasePool := (.node gPool6p67_pool67_part_0104
    gPool6p67_pool67_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0107 : BasePool := (.node gPool6p67_pool67_part_0103
    gPool6p67_pool67_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0108 : BasePool := (.node gPool6p67_pool67_part_0100
    gPool6p67_pool67_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0109 : BasePool := (.leaf ⟨((6185, 5120, -1960), (160,
    2785,
    7780), (5480, -5860,
    1985)), 1, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0110 : BasePool := (.leaf ⟨((-1015, -1160, -8120),
    (-6680,
    4865, 140), (4760, 6580,
    -1535)), 4, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0111 : BasePool := (.node gPool6p67_pool67_part_0109
    gPool6p67_pool67_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0112 : BasePool := (.leaf ⟨((7155, 1494, -3858), (3210,
    -6867, 3294), (-2610,
    -4350, -6525)), 0, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0113 : BasePool := (.leaf ⟨((3385, 6748, 3364), (-6020,
    4639, -3248), (-4540,
    -1120, 6815)), 1, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0114 : BasePool := (.node gPool6p67_pool67_part_0112
    gPool6p67_pool67_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0115 : BasePool := (.node gPool6p67_pool67_part_0111
    gPool6p67_pool67_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0116 : BasePool := (.leaf ⟨((-6815, 2320, 4060), (4480,
    1183, 6844),
    (1340, 7844, -2233)), 1, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0117 : BasePool := (.leaf ⟨((-1985, 868, -7976), (-7780,
    1799, 2132), (1960,
    8020, 385)), 1, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0118 : BasePool := (.node gPool6p67_pool67_part_0116
    gPool6p67_pool67_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0119 : BasePool := (.leaf ⟨((2015, 4400, -6700), (1760,
    6497, 4796), (7820,
    -2596, 647)), 1, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0120 : BasePool := (.leaf ⟨((-5215, 5120, -3860), (5488,
    991, -6100), (-3316, -6412,
    -4025)), 2, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0121 : BasePool := (.node gPool6p67_pool67_part_0119
    gPool6p67_pool67_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0122 : BasePool := (.node gPool6p67_pool67_part_0118
    gPool6p67_pool67_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0123 : BasePool := (.node gPool6p67_pool67_part_0115
    gPool6p67_pool67_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0124 : BasePool := (.node gPool6p67_pool67_part_0108
    gPool6p67_pool67_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0125 : BasePool := (.node gPool6p67_pool67_part_0093
    gPool6p67_pool67_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0126 : BasePool := (.node gPool6p67_pool67_part_0062
    gPool6p67_pool67_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0127 : BasePool := (.leaf ⟨((-6185, -4760,
    2720), (-4760, 6697, 896), (-2720, -896, -7753)), 2, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0128 : BasePool := (.leaf ⟨((-2615, -6320, 4640),
    (3760, -5303, -5104), (6880, 496, 4553)), 2, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0129 : BasePool := (.node gPool6p67_pool67_part_0127
    gPool6p67_pool67_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0130 : BasePool := (.leaf ⟨((-65, 1540, 8120),
    (-8260, 263, -116), (-280, -8116, 1537)), 2, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0131 : BasePool := (.leaf ⟨((2815, 3916, -6712), (-5260,
    6215, 1420), (5720, 3788, 4609)), 2, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0132 : BasePool := (.node gPool6p67_pool67_part_0130
    gPool6p67_pool67_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0133 : BasePool := (.node gPool6p67_pool67_part_0129
    gPool6p67_pool67_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0134 : BasePool := (.leaf ⟨((2425, -4628, 6404),
    (5300, 5921, 2272), (-5860, 3440, 4705)), 2, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0135 : BasePool := (.leaf ⟨((-2785, 580, 7760), (-2332,
    7801, -1420), (-7424, -2668, -2465)), 3, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0136 : BasePool := (.node gPool6p67_pool67_part_0134
    gPool6p67_pool67_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0137 : BasePool := (.leaf ⟨((-5953, 5704, -580),
    (2696, 2047, -7540), (-5060, -5620, -3335)), 3, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0138 : BasePool := (.leaf ⟨((2135, 7984, -88), (6160,
    -1705, -5240), (-5080, 1288, -6391)), 3, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0139 : BasePool := (.node gPool6p67_pool67_part_0137
    gPool6p67_pool67_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0140 : BasePool := (.node gPool6p67_pool67_part_0136
    gPool6p67_pool67_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0141 : BasePool := (.node gPool6p67_pool67_part_0133
    gPool6p67_pool67_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0142 : BasePool := (.leaf ⟨((-2615,
    6320, -4640), (-3760, -5303, -5104), (-6880, 496, 4553)), 3, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0143 : BasePool := (.leaf ⟨((2815, -3916,
    6712), (5260, 6215, 1420), (-5720, 3788, 4609)), 3, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0144 : BasePool := (.node gPool6p67_pool67_part_0142
    gPool6p67_pool67_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0145 : BasePool := (.leaf ⟨((-575, -8200,
    860), (-8168, 449, -1180), (1124, -932, -8135)), 4, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0146 : BasePool := (.leaf ⟨((5641, -88, -6040),
    (1240, 8105, 1040), (5912, -1616, 5545)), 4, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0147 : BasePool := (.node gPool6p67_pool67_part_0145
    gPool6p67_pool67_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0148 : BasePool := (.node gPool6p67_pool67_part_0144
    gPool6p67_pool67_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0149 : BasePool := (.leaf ⟨((5335, -328,
    -6304), (-4280, 5879, -3928), (4640, 5800, 3625)), 4, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0150 : BasePool := (.leaf ⟨((-1985, -868, 7976),
    (7780, 1799, 2132), (-1960, 8020, 385)), 4, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0151 : BasePool := (.node gPool6p67_pool67_part_0149
    gPool6p67_pool67_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0152 : BasePool := (.leaf ⟨((3385, 7244, -2092),
    (6740, -3935, -2720), (-3380, -592, -7519)), 4, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0153 : BasePool := (.leaf ⟨((-2785, 1348, -7664),
    (7580, 2311, -2348), (1760, -7820, -2015)), 4, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0154 : BasePool := (.node gPool6p67_pool67_part_0152
    gPool6p67_pool67_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0155 : BasePool := (.node gPool6p67_pool67_part_0151
    gPool6p67_pool67_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0156 : BasePool := (.node gPool6p67_pool67_part_0148
    gPool6p67_pool67_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0157 : BasePool := (.node gPool6p67_pool67_part_0141
    gPool6p67_pool67_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0158 : BasePool := (.leaf ⟨((4295, 5564, 4348), (-3940,
    -2335, 6880), (5860, -5648, 1439)), 2, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0159 : BasePool := (.leaf ⟨((185, -3380, -7540), (-3380,
    -6913, 3016), (-7540, 3016, -1537)), 3, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0160 : BasePool := (.node gPool6p67_pool67_part_0158
    gPool6p67_pool67_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0161 : BasePool := (.leaf ⟨((-2755, -1102, 7714), (-190,
    8189, 1102), (-7790, 190, -2755)), 2, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0162 : BasePool := (.leaf ⟨((7175, -2572, -3196), (3500,
    479, 7472), (-2140, -7840, 1505)), 1, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0163 : BasePool := (.node gPool6p67_pool67_part_0161
    gPool6p67_pool67_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0164 : BasePool := (.node gPool6p67_pool67_part_0160
    gPool6p67_pool67_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0165 : BasePool := (.leaf ⟨((6905, -3676, -2668), (-860,
    -5825, 5800), (-4460, -4568, -5249)), 1, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0166 : BasePool := (.leaf ⟨((-575, 5800, -5860), (8200,
    1015, 200), (860, -5800, -5825)), 2, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0167 : BasePool := (.node gPool6p67_pool67_part_0165
    gPool6p67_pool67_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0168 : BasePool := (.leaf ⟨((55, 3632, -7424), (-8240,
    599,
    232), (640, 7400, 3625)), 3, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0169 : BasePool := (.leaf ⟨((1015, -7192, 3944), (6680,
    3031, 3808), (-4760, 2720, 6185)), 4, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0170 : BasePool := (.node gPool6p67_pool67_part_0168
    gPool6p67_pool67_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0171 : BasePool := (.node gPool6p67_pool67_part_0167
    gPool6p67_pool67_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0172 : BasePool := (.node gPool6p67_pool67_part_0164
    gPool6p67_pool67_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0173 : BasePool := (.leaf ⟨((-5565, 6030, -990), (-6066,
    -5613, -90), (-738, 666, 8205)), 0, 1, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0174 : BasePool := (.leaf ⟨((-2687, 6184, 4780), (7816,
    2113, 1660), (20, 5060, -6535)), 1, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0175 : BasePool := (.node gPool6p67_pool67_part_0173
    gPool6p67_pool67_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0176 : BasePool := (.leaf ⟨((-5975, -4400, 3640), (-1232,
    -4151, -7040), (5576, -5632, 2345)), 1, 1, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0177 : BasePool := (.leaf ⟨((-4703, 6796, -80), (-5996,
    -4103, 3940), (3200, 2300, 7265)), 1, 1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0178 : BasePool := (.node gPool6p67_pool67_part_0176
    gPool6p67_pool67_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0179 : BasePool := (.node gPool6p67_pool67_part_0175
    gPool6p67_pool67_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0180 : BasePool := (.leaf ⟨((-8033, -944, -1700), (1856,
    -1567, -7900), (580, -8060, 1735)), 1, 1,
    19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0181 : BasePool := (.leaf ⟨((4553, -6160, 3104), (-2320,
    2135, 7640), (-6496, -5080, -553)), 1, 2, 6,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0182 : BasePool := (.node gPool6p67_pool67_part_0180
    gPool6p67_pool67_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0183 : BasePool := (.leaf ⟨((-5887, 4760, -3316), (-5800,
    -4735, 3500), (116, 4820, 6713)), 1, 2,
    11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0184 : BasePool := (.leaf ⟨((-1663, 6380, -4984), (7340,
    3335, 1820), (3416, -4060, -6337)), 1, 2, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0185 : BasePool := (.node gPool6p67_pool67_part_0183
    gPool6p67_pool67_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0186 : BasePool := (.node gPool6p67_pool67_part_0182
    gPool6p67_pool67_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0187 : BasePool := (.node gPool6p67_pool67_part_0179
    gPool6p67_pool67_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0188 : BasePool := (.node gPool6p67_pool67_part_0172
    gPool6p67_pool67_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0189 : BasePool := (.node gPool6p67_pool67_part_0157
    gPool6p67_pool67_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0190 : BasePool := (.leaf ⟨((-3935, -3104, -6572),
    (-3760,
    7265,
    -1180), (6220, 2428, -4871)), 1, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0191 : BasePool := (.leaf ⟨((-6815, -4388, -1616), (-580,
    -2041,
    7988), (-4640, 6700, 1375)), 1, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0192 : BasePool := (.node gPool6p67_pool67_part_0190
    gPool6p67_pool67_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0193 : BasePool := (.leaf ⟨((1663, -3416, 7340), (-4984,
    -6337, -1820), (6380, -4060, -3335)), 2, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0194 : BasePool := (.leaf ⟨((4025, 3316, -6412), (3860,
    5215, 5120), (6100, -5488, 991)), 3, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0195 : BasePool := (.node gPool6p67_pool67_part_0193
    gPool6p67_pool67_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0196 : BasePool := (.node gPool6p67_pool67_part_0192
    gPool6p67_pool67_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0197 : BasePool := (.leaf ⟨((1663, 3284, 7400),
    (8084, -263, -1700), (-440, 7580, -3265)), 4, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0198 : BasePool := (.leaf ⟨((1337, -1484, 8020), (4084,
    -6913, -1960), (7060, 4280, -385)), 4, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0199 : BasePool := (.node gPool6p67_pool67_part_0197
    gPool6p67_pool67_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0200 : BasePool := (.leaf ⟨((4031, 4540, 5608), (4292,
    3655, -6044), (-5800, 5860, -575)), 4, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0201 : BasePool := (.leaf ⟨((-7265, -3940, 80), (2300,
    -4103,
    6796), (-3200, 5996, 4703)), 4, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0202 : BasePool := (.node gPool6p67_pool67_part_0200
    gPool6p67_pool67_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0203 : BasePool := (.node gPool6p67_pool67_part_0199
    gPool6p67_pool67_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0204 : BasePool := (.node gPool6p67_pool67_part_0196
    gPool6p67_pool67_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0205 : BasePool := (.leaf ⟨((-6815, -4672,
    -196), (2320, -3679, 7028), (-4060, 5740, 4345)), 4, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0206 : BasePool := (.leaf ⟨((-2345, 5576, -5632),
    (-3640, -5975, -4400), (-7040, 1232, 4151)), 4, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0207 : BasePool := (.node gPool6p67_pool67_part_0205
    gPool6p67_pool67_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0208 : BasePool := (.leaf ⟨((-1535, -4984,
    -6412), (-4760, -4735, 4820), (-6580, 4588, -1991)), 4, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0209 : BasePool := (.leaf ⟨((-5945, -5684,
    -812), (-4060, 3335, 6380), (-4060, 4988, -5191)), 1, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0210 : BasePool := (.node gPool6p67_pool67_part_0208
    gPool6p67_pool67_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0211 : BasePool := (.node gPool6p67_pool67_part_0207
    gPool6p67_pool67_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0212 : BasePool := (.leaf ⟨((5369, 892, -6220), (-1540,
    -7745, -2440), (-6092, 2744, -4865)), 3, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0213 : BasePool := (.leaf ⟨((7585, -3220, 640), (-140,
    -1927, -8036), (3280, 7364, -1823)), 3, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0214 : BasePool := (.node gPool6p67_pool67_part_0212
    gPool6p67_pool67_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0215 : BasePool := (.leaf ⟨((505, 7316, -3812), (4460,
    -3455, -6040), (-6940, -1688, -4159)), 3, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0216 : BasePool := (.leaf ⟨((-8163, 666, -1110), (-1110,
    45,
    8190), (666, 8238, 45)), 0, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0217 : BasePool := (.node gPool6p67_pool67_part_0215
    gPool6p67_pool67_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0218 : BasePool := (.node gPool6p67_pool67_part_0214
    gPool6p67_pool67_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0219 : BasePool := (.node gPool6p67_pool67_part_0211
    gPool6p67_pool67_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0220 : BasePool := (.node gPool6p67_pool67_part_0204
    gPool6p67_pool67_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0221 : BasePool := (.leaf ⟨((65, -8008, -2044), (8120,
    -319,
    1508), (-1540, -2020, 7865)),
    1, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0222 : BasePool := (.leaf ⟨((7255, 3248, 2264), (-3440,
    7511, 248), (-1960, -1160, 7945)), 4, 5, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0223 : BasePool := (.node gPool6p67_pool67_part_0221
    gPool6p67_pool67_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0224 : BasePool := (.leaf ⟨((-545, 3760, -7340), (-8240,
    55,
    640), (340, 7360, 3745)), 1, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0225 : BasePool := (.leaf ⟨((-1015, 1160, 8120), (6680,
    4865, 140), (-4760, 6580, -1535)), 1, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0226 : BasePool := (.node gPool6p67_pool67_part_0224
    gPool6p67_pool67_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0227 : BasePool := (.node gPool6p67_pool67_part_0223
    gPool6p67_pool67_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0228 : BasePool := (.leaf ⟨((4025, 1388, -7084), (6100,
    -4991, 2488), (-3860, -6440, -3455)), 1, 6, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0229 : BasePool := (.leaf ⟨((589, 8170, -1102), (-2698,
    1235, 7714), (7790, -190, 2755)), 2, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0230 : BasePool := (.node gPool6p67_pool67_part_0228
    gPool6p67_pool67_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0231 : BasePool := (.leaf ⟨((-4865, 4340, -5080), (-1780,
    5215, 6160), (6440, 4720, -2135)), 4, 0, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0232 : BasePool := (.leaf ⟨((-8163, 1266, 270), (990,
    4995,
    6510), (834, 6462, -5085)), 0, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0233 : BasePool := (.node gPool6p67_pool67_part_0231
    gPool6p67_pool67_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0234 : BasePool := (.node gPool6p67_pool67_part_0230
    gPool6p67_pool67_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0235 : BasePool := (.node gPool6p67_pool67_part_0227
    gPool6p67_pool67_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0236 : BasePool := (.leaf ⟨((3885, 4158, -5994), (4590,
    3885, 5670), (5670, -5994, -483)),
    0, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0237 : BasePool := (.leaf ⟨((3265, -5800, 4900), (7400,
    3625, -640), (-1700, 4640, 6625)), 3, 0,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0238 : BasePool := (.node gPool6p67_pool67_part_0236
    gPool6p67_pool67_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0239 : BasePool := (.leaf ⟨((-2541, -3510, 7038), (7830,
    -435, 2610), (-738, 7470, 3459)), 0, 3,
    1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0240 : BasePool := (.leaf ⟨((7875, -1650, -1890), (-2466,
    -6237, -4830), (-462, 5166, -6435)), 0, 4, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0241 : BasePool := (.node gPool6p67_pool67_part_0239
    gPool6p67_pool67_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0242 : BasePool := (.node gPool6p67_pool67_part_0238
    gPool6p67_pool67_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0243 : BasePool := (.leaf ⟨((-4995, -5802, 3114), (4410,
    -45, 6990), (-4890, 5886, 3123)),
    0, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0244 : BasePool := (.leaf ⟨((5085, -1494, 6342), (5370,
    5517, -3006), (-3690, 5970, 4365)), 0, 6,
    8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0245 : BasePool := (.node gPool6p67_pool67_part_0243
    gPool6p67_pool67_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0246 : BasePool := (.leaf ⟨((1725, -8082, 126), (-2610,
    -435, 7830), (-7650, -1674, -2643)), 0,
    6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0247 : BasePool := (.leaf ⟨((435, 7470, -3510), (2610,
    -3459, -7038), (-7830, -738, -2541)), 0, 6,
    18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0248 : BasePool := (.node gPool6p67_pool67_part_0246
    gPool6p67_pool67_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0249 : BasePool := (.node gPool6p67_pool67_part_0245
    gPool6p67_pool67_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0250 : BasePool := (.node gPool6p67_pool67_part_0242
    gPool6p67_pool67_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0251 : BasePool := (.node gPool6p67_pool67_part_0235
    gPool6p67_pool67_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0252 : BasePool := (.node gPool6p67_pool67_part_0220
    gPool6p67_pool67_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0253 : BasePool := (.node gPool6p67_pool67_part_0189
    gPool6p67_pool67_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0254 : BasePool := (.node gPool6p67_pool67_part_0126
    gPool6p67_pool67_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0255 : BasePool := (.leaf ⟨((-189, 7098, 4230),
    (3402, -3789, 6510), (7530, 1890, -2835)), 0, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0256 : BasePool := (.leaf ⟨((-861, 7290, 3798), (7830,
    -435, 2610), (2502, 3870, -6861)), 0, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0257 : BasePool := (.node gPool6p67_pool67_part_0255
    gPool6p67_pool67_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0258 : BasePool := (.leaf ⟨((5569, 5992, 1180), (-4120,
    4865, -5260), (-4508, 2956, 6265)), 1, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0259 : BasePool := (.leaf ⟨((4169, -6208, -3520), (-3520,
    -5335, 5240), (-6208, -1144, -5335)), 1, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0260 : BasePool := (.node gPool6p67_pool67_part_0258
    gPool6p67_pool67_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0261 : BasePool := (.node gPool6p67_pool67_part_0257
    gPool6p67_pool67_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0262 : BasePool := (.leaf ⟨((-3625, 4640,
    -5800), (-6304, -5335, -328), (-3928, 4280, 5879)), 1, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0263 : BasePool := (.leaf ⟨((2111, 6500,
    -4648), (-6748, 4025, 2564), (4280, 3140, 6335)), 1, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0264 : BasePool := (.node gPool6p67_pool67_part_0262
    gPool6p67_pool67_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0265 : BasePool := (.leaf ⟨((-7255, 3440,
    -1960), (1264, -1865, -7952), (-3752, -7280, 1111)), 1, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0266 : BasePool := (.leaf ⟨((1193, -7120,
    -4024), (-2960, 3415, -6920), (7624, 2440, -2057)), 1, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0267 : BasePool := (.node gPool6p67_pool67_part_0265
    gPool6p67_pool67_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0268 : BasePool := (.node gPool6p67_pool67_part_0264
    gPool6p67_pool67_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0269 : BasePool := (.node gPool6p67_pool67_part_0261
    gPool6p67_pool67_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0270 : BasePool := (.leaf ⟨((71, 8060, -1828), (5828,
    -1345,
    -5704), (-5860, -1240, -5695)), 1, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0271 : BasePool := (.leaf ⟨((-3233, 6880, 3244), (-2320,
    2465, -7540), (-7244, -3860, 967)), 1, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0272 : BasePool := (.node gPool6p67_pool67_part_0270
    gPool6p67_pool67_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0273 : BasePool := (.leaf ⟨((-2815, 5720, -5260), (-6712,
    -4609, -1420), (-3916, 3788, 6215)), 1, 4, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0274 : BasePool := (.leaf ⟨((-2465, 1420, -7760), (2668,
    7801, 580), (7424, -2332, -2785)), 1, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0275 : BasePool := (.node gPool6p67_pool67_part_0273
    gPool6p67_pool67_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0276 : BasePool := (.node gPool6p67_pool67_part_0272
    gPool6p67_pool67_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0277 : BasePool := (.leaf ⟨((97, 7804, -2720), (4196,
    2297,
    6740), (7120, -1460, -3935)), 1, 4, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0278 : BasePool := (.leaf ⟨((-6905, 3364, 3052), (1340,
    6815, -4480), (-4340, -3248, -6239)), 1, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0279 : BasePool := (.node gPool6p67_pool67_part_0277
    gPool6p67_pool67_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0280 : BasePool := (.leaf ⟨((-1735, 7340, 3380), (-6100,
    -3457, 4376), (5300, -1576, 6143)), 1, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0281 : BasePool := (.leaf ⟨((7105, -3944, -1508), (-1960,
    -5695, 5660), (-3740, -4508, -5831)), 1, 6, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0282 : BasePool := (.node gPool6p67_pool67_part_0280
    gPool6p67_pool67_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0283 : BasePool := (.node gPool6p67_pool67_part_0279
    gPool6p67_pool67_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0284 : BasePool := (.node gPool6p67_pool67_part_0276
    gPool6p67_pool67_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0285 : BasePool := (.node gPool6p67_pool67_part_0269
    gPool6p67_pool67_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0286 : BasePool := (.leaf ⟨((4823, -6136, -2720), (6664,
    4777, 1040), (800,
    -2800, 7735)), 2, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0287 : BasePool := (.leaf ⟨((5945, 140, 5740), (5684,
    1025,
    -5912), (-812, 8200,
    641)), 2, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0288 : BasePool := (.node gPool6p67_pool67_part_0286
    gPool6p67_pool67_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0289 : BasePool := (.leaf ⟨((2233, 7660, 2156), (-6380,
    385,
    5240), (4756, -3080,
    6017)), 2, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0290 : BasePool := (.leaf ⟨((-4031, -7160, -892), (7192,
    -3905, -1156), (580, -1340,
    8135)), 2, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0291 : BasePool := (.node gPool6p67_pool67_part_0289
    gPool6p67_pool67_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0292 : BasePool := (.node gPool6p67_pool67_part_0288
    gPool6p67_pool67_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0293 : BasePool := (.leaf ⟨((2015, -7540, -2720), (3284,
    3335, -6812),
    (7312, 580, 3809)), 2, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0294 : BasePool := (.leaf ⟨((-1495, 6440, 4960), (7976,
    2135, -368), (-1568,
    4720, -6601)), 2, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0295 : BasePool := (.node gPool6p67_pool67_part_0293
    gPool6p67_pool67_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0296 : BasePool := (.leaf ⟨((1609, -8000, -1312), (4288,
    1975, -6784),
    (6880, 640, 4535)), 2, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0297 : BasePool := (.leaf ⟨((3871, -6500, -3328), (-572,
    -4025, 7196), (-7280,
    -3140, -2335)), 2, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0298 : BasePool := (.node gPool6p67_pool67_part_0296
    gPool6p67_pool67_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0299 : BasePool := (.node gPool6p67_pool67_part_0295
    gPool6p67_pool67_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0300 : BasePool := (.node gPool6p67_pool67_part_0292
    gPool6p67_pool67_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0301 : BasePool := (.leaf ⟨((1537, 7540, -3016), (-7540,
    185, -3380), (-3016, 3380, 6913)), 2, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0302 : BasePool := (.leaf ⟨((5855, -5740, -1040), (5684,
    5945,
    -812), (1312, -140, 8159)), 2, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0303 : BasePool := (.node gPool6p67_pool67_part_0301
    gPool6p67_pool67_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0304 : BasePool := (.leaf ⟨((-2233, -7900, -956), (-4060,
    1985, -6920), (6844, -1400, -4417)), 2, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0305 : BasePool := (.leaf ⟨((-2335, 6980, 3760), (-7708,
    -1081, -2780), (-1856, -4292, 6815)), 2, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0306 : BasePool := (.node gPool6p67_pool67_part_0304
    gPool6p67_pool67_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0307 : BasePool := (.node gPool6p67_pool67_part_0303
    gPool6p67_pool67_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0308 : BasePool := (.leaf ⟨((2345, 7040,
    3640), (5632, -4151, 4400), (5576, 1232, -5975)), 2, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0309 : BasePool := (.leaf ⟨((7295, -2260, 3160),
    (2668, 7801, -580), (-2824, 1532, 7615)), 2, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0310 : BasePool := (.node gPool6p67_pool67_part_0308
    gPool6p67_pool67_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0311 : BasePool := (.leaf ⟨((6217, -1856, 5120),
    (1856, -6583, -4640), (5120, 4640, -4535)), 2, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0312 : BasePool := (.leaf ⟨((-1025, 8200, 140), (7112,
    959, -4100), (-4084, -388, -7175)), 2, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0313 : BasePool := (.node gPool6p67_pool67_part_0311
    gPool6p67_pool67_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0314 : BasePool := (.node gPool6p67_pool67_part_0310
    gPool6p67_pool67_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0315 : BasePool := (.node gPool6p67_pool67_part_0307
    gPool6p67_pool67_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0316 : BasePool := (.node gPool6p67_pool67_part_0300
    gPool6p67_pool67_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0317 : BasePool := (.node gPool6p67_pool67_part_0285
    gPool6p67_pool67_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0318 : BasePool := (.leaf ⟨((4729, 6028, -3100), (-1420,
    -2815, -7640), (-6628, 4904, -575)), 2, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0319 : BasePool := (.leaf ⟨((-3935, -6572, 3104), (6220,
    -4871, -2428), (3760, 1180, 7265)), 2, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0320 : BasePool := (.node gPool6p67_pool67_part_0318
    gPool6p67_pool67_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0321 : BasePool := (.leaf ⟨((385, -7976, 2132), (-1960,
    1985, 7780), (-8020, -868, -1799)), 2, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0322 : BasePool := (.leaf ⟨((-5545, 5912, -1616), (6040,
    5641, -88), (1040, -1240, -8105)), 2, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0323 : BasePool := (.node gPool6p67_pool67_part_0321
    gPool6p67_pool67_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0324 : BasePool := (.node gPool6p67_pool67_part_0320
    gPool6p67_pool67_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0325 : BasePool := (.leaf ⟨((-4865, 5428, 3896), (-6580,
    -4729, -1628), (1160, -4060, 7105)), 2, 6,
    6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0326 : BasePool := (.leaf ⟨((-4295, -6668, 2324), (-7060,
    4001, -1568), (140, -2800, -7775)), 2, 6, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0327 : BasePool := (.node gPool6p67_pool67_part_0325
    gPool6p67_pool67_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0328 : BasePool := (.leaf ⟨((4729, 6572, 1660), (-6700,
    4225, 2360), (1028, -2696, 7745)), 3, 1, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0329 : BasePool := (.leaf ⟨((-673, 8236, -160), (2764,
    377,
    7780), (7760, 580, -2785)), 3, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0330 : BasePool := (.node gPool6p67_pool67_part_0328
    gPool6p67_pool67_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0331 : BasePool := (.node gPool6p67_pool67_part_0327
    gPool6p67_pool67_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0332 : BasePool := (.node gPool6p67_pool67_part_0324
    gPool6p67_pool67_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0333 : BasePool := (.leaf ⟨((3529, 7472, 160), (-7120,
    3415,
    -2440), (-2272, 904, 7895)), 3,
    1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0334 : BasePool := (.leaf ⟨((-1415, 6380, -5060), (2068,
    5249, 6040), (7876, -232, -2495)), 3, 1, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0335 : BasePool := (.node gPool6p67_pool67_part_0333
    gPool6p67_pool67_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0336 : BasePool := (.leaf ⟨((-6719, 4808, 220), (1000,
    1025,
    8140), (4708, 6644, -1415)), 3, 1, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0337 : BasePool := (.leaf ⟨((-1751, -6520, 4768), (-4232,
    -3415, -6224), (6880, -3760, -2615)), 3, 3, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0338 : BasePool := (.node gPool6p67_pool67_part_0336
    gPool6p67_pool67_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0339 : BasePool := (.node gPool6p67_pool67_part_0335
    gPool6p67_pool67_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0340 : BasePool := (.leaf ⟨((3017, 4480, -6256), (-5120,
    6185, 1960), (5744, 3160, 5033)),
    3, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0341 : BasePool := (.leaf ⟨((-4873, 6280, 2264), (5240,
    5335, -3520), (-4136, -640, -7127)), 3, 3,
    2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0342 : BasePool := (.node gPool6p67_pool67_part_0340
    gPool6p67_pool67_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0343 : BasePool := (.leaf ⟨((-959, -6520, -4988), (-3512,
    4865, -5684), (7420, 1460, -3335)), 3,
    3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0344 : BasePool := (.leaf ⟨((-3335, -7540, 580), (3284,
    -2015, -7312), (6812, -2720, 3809)), 3, 3, 4,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0345 : BasePool := (.node gPool6p67_pool67_part_0343
    gPool6p67_pool67_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0346 : BasePool := (.node gPool6p67_pool67_part_0342
    gPool6p67_pool67_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0347 : BasePool := (.node gPool6p67_pool67_part_0339
    gPool6p67_pool67_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0348 : BasePool := (.node gPool6p67_pool67_part_0332
    gPool6p67_pool67_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0349 : BasePool := (.leaf ⟨((-7609, 3220, 212), (3188,
    7585,
    -784), (-500,
    -640, -8225)), 3, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0350 : BasePool := (.leaf ⟨((-3745, -7340, -640), (5684,
    -3335, 4988), (-4688, 1820,
    6559)), 3, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0351 : BasePool := (.node gPool6p67_pool67_part_0349
    gPool6p67_pool67_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0352 : BasePool := (.leaf ⟨((833, 7420, -3544), (-4540,
    3385, 6020), (6856, 1340,
    4417)), 3, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0353 : BasePool := (.leaf ⟨((1505, 7840, -2140), (-976,
    2335, 7868), (8068, -1180, 1351)),
    3, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0354 : BasePool := (.node gPool6p67_pool67_part_0352
    gPool6p67_pool67_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0355 : BasePool := (.node gPool6p67_pool67_part_0351
    gPool6p67_pool67_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0356 : BasePool := (.leaf ⟨((1865, 3760, -7120), (-1616,
    -6985, -4112), (-7888,
    2320, -841)), 3, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0357 : BasePool := (.leaf ⟨((3839, -5480, -4852), (5048,
    -1985, 6236), (-5300, -5860,
    2425)), 3, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0358 : BasePool := (.node gPool6p67_pool67_part_0356
    gPool6p67_pool67_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0359 : BasePool := (.leaf ⟨((-185, 5660, -6020), (-2524,
    5695, 5432), (7868, 1960,
    1601)), 3, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0360 : BasePool := (.leaf ⟨((1537, 5684, 5800), (-5516,
    5063, -3500), (-5960, -3220,
    4735)), 3, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0361 : BasePool := (.node gPool6p67_pool67_part_0359
    gPool6p67_pool67_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0362 : BasePool := (.node gPool6p67_pool67_part_0358
    gPool6p67_pool67_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0363 : BasePool := (.node gPool6p67_pool67_part_0355
    gPool6p67_pool67_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0364 : BasePool := (.leaf ⟨((-6265, 2956, 4508), (-5260,
    -4865,
    -4120), (1180, -5992, 5569)), 3, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0365 : BasePool := (.leaf ⟨((-1535, -7756, -2408), (140,
    2425,
    -7900), (8120, -1508, -319)), 3, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0366 : BasePool := (.node gPool6p67_pool67_part_0364
    gPool6p67_pool67_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0367 : BasePool := (.leaf ⟨((2785, -5008, 5956), (3520,
    -4831,
    -5708), (6940, 4460, 505)), 3, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0368 : BasePool := (.leaf ⟨((65, 2044, -8008), (1540,
    7865,
    2020),
    (8120, -1508, -319)), 3, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0369 : BasePool := (.node gPool6p67_pool67_part_0367
    gPool6p67_pool67_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0370 : BasePool := (.node gPool6p67_pool67_part_0366
    gPool6p67_pool67_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0371 : BasePool := (.leaf ⟨((7735, -1552, 2464), (2320,
    7511,
    -2552), (-1760, 3080, 7465)), 3, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0372 : BasePool := (.leaf ⟨((1985, 7972, -904), (3620,
    -1721,
    -7228), (-7160, 1340, -3905)), 3, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0373 : BasePool := (.node gPool6p67_pool67_part_0371
    gPool6p67_pool67_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0374 : BasePool := (.leaf ⟨((-7265, -1312, -3716), (80,
    -7841, 2612), (-3940, 2260, 6905)), 3, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0375 : BasePool := (.leaf ⟨((-5335, -5960, -2080), (4280,
    -5417, 4544), (-4640, 1856, 6583)), 3, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0376 : BasePool := (.node gPool6p67_pool67_part_0374
    gPool6p67_pool67_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0377 : BasePool := (.node gPool6p67_pool67_part_0373
    gPool6p67_pool67_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0378 : BasePool := (.node gPool6p67_pool67_part_0370
    gPool6p67_pool67_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0379 : BasePool := (.node gPool6p67_pool67_part_0363
    gPool6p67_pool67_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0380 : BasePool := (.node gPool6p67_pool67_part_0348
    gPool6p67_pool67_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0381 : BasePool := (.node gPool6p67_pool67_part_0317
    gPool6p67_pool67_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0382 : BasePool := (.leaf ⟨((6815, 580, 4640), (-2780,
    7097,
    3196), (-3760, -4196, 6047)), 3, 5, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0383 : BasePool := (.leaf ⟨((2015, -500, 8000), (6100,
    5447,
    -1196), (-5200, 6196, 1697)), 3, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0384 : BasePool := (.node gPool6p67_pool67_part_0382
    gPool6p67_pool67_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0385 : BasePool := (.leaf ⟨((-2015, -5200, 6100), (8000,
    -1697, 1196), (500, 6196, 5447)), 3, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0386 : BasePool := (.leaf ⟨((-3335, 4988, -5684), (-7420,
    -959, 3512), (1460, 6520, 4865)), 3, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0387 : BasePool := (.node gPool6p67_pool67_part_0385
    gPool6p67_pool67_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0388 : BasePool := (.node gPool6p67_pool67_part_0384
    gPool6p67_pool67_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0389 : BasePool := (.leaf ⟨((1015, -5800, 5800), (-6440,
    -4183, -3056), (5080, -4144, -5033)), 3, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0390 : BasePool := (.leaf ⟨((7775, -1568, 2324), (2800,
    4001, -6668), (140, 7060, 4295)), 3, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0391 : BasePool := (.node gPool6p67_pool67_part_0389
    gPool6p67_pool67_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0392 : BasePool := (.leaf ⟨((-7265, 3200, -2300), (80,
    -4703, -6796), (-3940, -5996, 4103)), 3, 6, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0393 : BasePool := (.leaf ⟨((6265, -5260, 1180), (3500,
    2593, -7024), (4100, 5824, 4193)), 3, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0394 : BasePool := (.node gPool6p67_pool67_part_0392
    gPool6p67_pool67_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0395 : BasePool := (.node gPool6p67_pool67_part_0391
    gPool6p67_pool67_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0396 : BasePool := (.node gPool6p67_pool67_part_0388
    gPool6p67_pool67_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0397 : BasePool := (.leaf ⟨((-959, 4988, -6520), (-7420,
    -3335, -1460), (-3512, 5684,
    4865)), 4, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0398 : BasePool := (.leaf ⟨((-5767, 5044, 3100), (-844,
    3583, -7400), (-5860, -5480,
    -1985)), 4, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0399 : BasePool := (.node gPool6p67_pool67_part_0397
    gPool6p67_pool67_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0400 : BasePool := (.leaf ⟨((-6401, 5132, -1000), (1420,
    185, -8140), (-5032,
    -6476, -1025)), 4, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0401 : BasePool := (.leaf ⟨((-3361, -6548, 3760), (3380,
    -4985, -5660), (6752,
    -764, 4705)), 4, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0402 : BasePool := (.node gPool6p67_pool67_part_0400
    gPool6p67_pool67_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0403 : BasePool := (.node gPool6p67_pool67_part_0399
    gPool6p67_pool67_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0404 : BasePool := (.leaf ⟨((-97, -4196, 7120), (7804,
    2297,
    1460),
    (-2720, 6740, 3935)), 4, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0405 : BasePool := (.leaf ⟨((-6535, 4060, -3020), (4196,
    7105, 472), (2828,
    -1160, -7679)), 4, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0406 : BasePool := (.node gPool6p67_pool67_part_0404
    gPool6p67_pool67_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0407 : BasePool := (.leaf ⟨((1601, 1960, -7868), (-5432,
    -5695, -2524),
    (-6020, 5660, 185)), 4, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0408 : BasePool := (.leaf ⟨((-4255, 4540, 5440), (-932,
    -6649, 4820), (7024,
    1868, 3935)), 4, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0409 : BasePool := (.node gPool6p67_pool67_part_0407
    gPool6p67_pool67_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0410 : BasePool := (.node gPool6p67_pool67_part_0406
    gPool6p67_pool67_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0411 : BasePool := (.node gPool6p67_pool67_part_0403
    gPool6p67_pool67_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0412 : BasePool := (.node gPool6p67_pool67_part_0396
    gPool6p67_pool67_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0413 : BasePool := (.leaf ⟨((575, 7900, -2360),
    (-4252, 2311, 6700), (7064, 748, 4225)), 4, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0414 : BasePool := (.leaf ⟨((2015, 6100, 5200), (7540,
    377,
    -3364), (-2720, 5564, -5473)), 4, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0415 : BasePool := (.node gPool6p67_pool67_part_0413
    gPool6p67_pool67_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0416 : BasePool := (.leaf ⟨((2815, -5260, 5720), (7540,
    377,
    -3364), (1880, 6364, 4927)), 4, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0417 : BasePool := (.leaf ⟨((-1535, 2408, -7756), (-8120,
    -319, 1508),
    (140, 7900, 2425)), 4, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0418 : BasePool := (.node gPool6p67_pool67_part_0416
    gPool6p67_pool67_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0419 : BasePool := (.node gPool6p67_pool67_part_0415
    gPool6p67_pool67_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0420 : BasePool := (.leaf ⟨((-5335, 3520, -5240), (-640,
    -7127,
    -4136), (-6280, -2264, 4873)), 4, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0421 : BasePool := (.leaf ⟨((-1375, 8128, -596), (-400,
    -671,
    -8228), (-8140, -1340, 505)), 4, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0422 : BasePool := (.node gPool6p67_pool67_part_0420
    gPool6p67_pool67_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0423 : BasePool := (.leaf ⟨((-3455, -7468, 776), (2260,
    -1849, -7732), (7160, -3020, 2815)), 4, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0424 : BasePool := (.leaf ⟨((-2425, 724, -7868), (-140,
    8225,
    800), (7900, 368, -2401)), 4, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0425 : BasePool := (.node gPool6p67_pool67_part_0423
    gPool6p67_pool67_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0426 : BasePool := (.node gPool6p67_pool67_part_0422
    gPool6p67_pool67_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0427 : BasePool := (.node gPool6p67_pool67_part_0419
    gPool6p67_pool67_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0428 : BasePool := (.leaf ⟨((1865, -7952,
    1264), (7280, 1111, -3752), (3440, 1960, 7255)), 4, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0429 : BasePool := (.leaf ⟨((1705, -496, 8072),
    (-3760, 7255, 1240), (-7160, -3928, 1271)), 4, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0430 : BasePool := (.node gPool6p67_pool67_part_0428
    gPool6p67_pool67_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0431 : BasePool := (.leaf ⟨((-7735, 16, -2912),
    (-1040, -7735, 2720), (-2720, 2912, 7241)), 4, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0432 : BasePool := (.leaf ⟨((-8135, 1460, 20), (-1420,
    -7937, 1816), (340, 1784, 8063)), 4, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0433 : BasePool := (.node gPool6p67_pool67_part_0431
    gPool6p67_pool67_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0434 : BasePool := (.node gPool6p67_pool67_part_0430
    gPool6p67_pool67_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0435 : BasePool := (.leaf ⟨((-2345, -5632, 5576),
    (-7040, 4151, 1232), (-3640, -4400, -5975)), 4, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0436 : BasePool := (.leaf ⟨((7415, -3416, 1288),
    (-1960, -6185, -5120), (3080, 4288, -6359)), 4, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0437 : BasePool := (.node gPool6p67_pool67_part_0435
    gPool6p67_pool67_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0438 : BasePool := (.leaf ⟨((-4025, 7196,
    572), (-3140, -2335, 7280), (6500, 3328, 3871)), 4, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0439 : BasePool := (.leaf ⟨((-5085, -5970,
    -2610), (-270, 3501, -7482), (6510, -4518, -2349)), 0, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0440 : BasePool := (.node gPool6p67_pool67_part_0438
    gPool6p67_pool67_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0441 : BasePool := (.node gPool6p67_pool67_part_0437
    gPool6p67_pool67_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0442 : BasePool := (.node gPool6p67_pool67_part_0434
    gPool6p67_pool67_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0443 : BasePool := (.node gPool6p67_pool67_part_0427
    gPool6p67_pool67_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0444 : BasePool := (.node gPool6p67_pool67_part_0412
    gPool6p67_pool67_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0445 : BasePool := (.leaf ⟨((2825, -7400, -2360), (1400,
    -1985, 7900), (-7640, -3100, 575)), 4, 0,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0446 : BasePool := (.leaf ⟨((-5565, -6030, 990), (6066,
    -5613, -90), (738, 666, 8205)), 0, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0447 : BasePool := (.node gPool6p67_pool67_part_0445
    gPool6p67_pool67_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0448 : BasePool := (.leaf ⟨((-553, 7640, 3104), (-5080,
    2135, -6160), (-6496, -2320, 4553)), 1, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0449 : BasePool := (.leaf ⟨((1663, -3284, -7400), (-8084,
    -263, -1700), (440, 7580, -3265)), 1, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0450 : BasePool := (.node gPool6p67_pool67_part_0448
    gPool6p67_pool67_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0451 : BasePool := (.node gPool6p67_pool67_part_0447
    gPool6p67_pool67_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0452 : BasePool := (.leaf ⟨((-2345, -5576, 5632), (3640,
    -5975, -4400), (7040, 1232, 4151)), 1, 5,
    4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0453 : BasePool := (.leaf ⟨((1015, 7192, -3944), (-6680,
    3031, 3808), (4760, 2720, 6185)), 1, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0454 : BasePool := (.node gPool6p67_pool67_part_0452
    gPool6p67_pool67_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0455 : BasePool := (.leaf ⟨((-6815, 4672, 196), (-2320,
    -3679, 7028), (4060, 5740, 4345)), 1, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0456 : BasePool := (.leaf ⟨((-7265, 3940, -80), (-2300,
    -4103, 6796), (3200, 5996, 4703)), 1, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0457 : BasePool := (.node gPool6p67_pool67_part_0455
    gPool6p67_pool67_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0458 : BasePool := (.node gPool6p67_pool67_part_0454
    gPool6p67_pool67_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0459 : BasePool := (.node gPool6p67_pool67_part_0451
    gPool6p67_pool67_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0460 : BasePool := (.leaf ⟨((-1535, 4984, 6412), (4760,
    -4735, 4820), (6580, 4588, -1991)), 1, 5,
    15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0461 : BasePool := (.leaf ⟨((-3455, 4372, -6104), (3860,
    -4729, -5572), (-6440, -5180, -65)), 1, 5, 20,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0462 : BasePool := (.node gPool6p67_pool67_part_0460
    gPool6p67_pool67_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0463 : BasePool := (.leaf ⟨((3385, -7244, 2092), (-6740,
    -3935, -2720), (3380, -592, -7519)), 1, 6,
    15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0464 : BasePool := (.leaf ⟨((3463, -5684, -4900), (-5684,
    1537, -5800), (4900, 5800, -3265)), 2, 4, 13,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0465 : BasePool := (.node gPool6p67_pool67_part_0463
    gPool6p67_pool67_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0466 : BasePool := (.node gPool6p67_pool67_part_0462
    gPool6p67_pool67_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0467 : BasePool := (.leaf ⟨((4319, 308, -7040), (-6380,
    -3335, -4060), (-2992, 7556, -1505)),
    2, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0468 : BasePool := (.leaf ⟨((4025, -3316, 6412), (-3860,
    5215, 5120), (-6100, -5488, 991)), 2, 5,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0469 : BasePool := (.node gPool6p67_pool67_part_0467
    gPool6p67_pool67_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0470 : BasePool := (.leaf ⟨((2593, -7540, 2176), (4780,
    3335, 5860), (-6224, -580, 5407)), 3, 3,
    4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0471 : BasePool := (.leaf ⟨((-4225, 3640, -6100), (-3944,
    -7105, -1508), (-5908, 2140, 5369)), 3, 3, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0472 : BasePool := (.node gPool6p67_pool67_part_0470
    gPool6p67_pool67_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0473 : BasePool := (.node gPool6p67_pool67_part_0469
    gPool6p67_pool67_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0474 : BasePool := (.node gPool6p67_pool67_part_0466
    gPool6p67_pool67_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0475 : BasePool := (.node gPool6p67_pool67_part_0459
    gPool6p67_pool67_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0476 : BasePool := (.leaf ⟨((-1535, 4760, 6580), (-4984,
    4735, -4588),
    (-6412, -4820, 1991)), 3, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0477 : BasePool := (.leaf ⟨((-3455, -4840, 5740), (-56,
    6335, 5308),
    (-7508, 2180, -2681)), 3, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0478 : BasePool := (.node gPool6p67_pool67_part_0476
    gPool6p67_pool67_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0479 : BasePool := (.leaf ⟨((1663, 3416, -7340), (4984,
    -6337,
    -1820), (-6380, -4060, -3335)), 3, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0480 : BasePool := (.leaf ⟨((4553, 6160, -3104), (2320,
    2135,
    7640), (6496, -5080, -553)), 4, 3, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0481 : BasePool := (.node gPool6p67_pool67_part_0479
    gPool6p67_pool67_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0482 : BasePool := (.node gPool6p67_pool67_part_0478
    gPool6p67_pool67_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0483 : BasePool := (.leaf ⟨((-5887, -4760, 3316),
    (5800, -4735, 3500), (-116, 4820, 6713)), 4, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0484 : BasePool := (.leaf ⟨((-1663, -6380, 4984),
    (-7340, 3335, 1820), (-3416, -4060, -6337)), 4, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0485 : BasePool := (.node gPool6p67_pool67_part_0483
    gPool6p67_pool67_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0486 : BasePool := (.leaf ⟨((-2687, -6184,
    -4780), (-7816, 2113, 1660), (-20, 5060, -6535)), 4, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0487 : BasePool := (.leaf ⟨((-8033, 944, 1700),
    (-1856, -1567, -7900), (-580, -8060, 1735)), 4, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0488 : BasePool := (.node gPool6p67_pool67_part_0486
    gPool6p67_pool67_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0489 : BasePool := (.node gPool6p67_pool67_part_0485
    gPool6p67_pool67_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0490 : BasePool := (.node gPool6p67_pool67_part_0482
    gPool6p67_pool67_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0491 : BasePool := (.leaf ⟨((-4703, -6796, 80), (5996,
    -4103, 3940), (-3200, 2300, 7265)), 4, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0492 : BasePool := (.leaf ⟨((-3935, 3104, 6572), (3760,
    7265, -1180), (-6220, 2428, -4871)), 4, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0493 : BasePool := (.node gPool6p67_pool67_part_0491
    gPool6p67_pool67_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0494 : BasePool := (.leaf ⟨((5945, -5684, -812), (5740,
    5855, 1040), (-140, -1312, 8159)), 4, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0495 : BasePool := (.leaf ⟨((-6185, -5464, -448), (3160,
    -4105, 6440), (-4480, 4648, 5161)), 4, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0496 : BasePool := (.node gPool6p67_pool67_part_0494
    gPool6p67_pool67_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0497 : BasePool := (.node gPool6p67_pool67_part_0493
    gPool6p67_pool67_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0498 : BasePool := (.leaf ⟨((-6815, 4388, 1616), (580,
    -2041, 7988), (4640, 6700, 1375)), 4, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0499 : BasePool := (.leaf ⟨((7255, -3248, -2264), (3440,
    7511, 248), (1960, -1160, 7945)), 1, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0500 : BasePool := (.node gPool6p67_pool67_part_0498
    gPool6p67_pool67_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0501 : BasePool := (.leaf ⟨((4735, -4760, -4820), (5800,
    5887, -116), (3500, -3316, 6713)), 1, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0502 : BasePool := (.leaf ⟨((8135, -1124, -932), (860,
    -575,
    8200), (-1180, -8168, -449)), 4, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0503 : BasePool := (.node gPool6p67_pool67_part_0501
    gPool6p67_pool67_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0504 : BasePool := (.node gPool6p67_pool67_part_0500
    gPool6p67_pool67_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0505 : BasePool := (.node gPool6p67_pool67_part_0497
    gPool6p67_pool67_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0506 : BasePool := (.node gPool6p67_pool67_part_0490
    gPool6p67_pool67_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0507 : BasePool := (.node gPool6p67_pool67_part_0475
    gPool6p67_pool67_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0508 : BasePool := (.node gPool6p67_pool67_part_0444
    gPool6p67_pool67_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0509 : BasePool := (.node gPool6p67_pool67_part_0381
    gPool6p67_pool67_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67_part_0510 : BasePool := (.node gPool6p67_pool67_part_0254
    gPool6p67_pool67_part_0509)

/-- Generated certificate root. -/
noncomputable def pool67 : BasePool := gPool6p67_pool67_part_0510

theorem pool67_ok : poolValid 19 29 dirs19 dirs29 pool67 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
