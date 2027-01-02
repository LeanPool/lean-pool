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
noncomputable abbrev gPool6p67_pool67Part0000 : BasePool := (.leaf ⟨((-6905, -3364, -3052),
    (-1340,
    6815, -4480), (4340, -3248, -6239)), 4, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0001 : BasePool := (.leaf ⟨((-1735, -7340, -3380), (6100,
    -3457, 4376), (-5300, -1576, 6143)), 4, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0002 : BasePool := (.node gPool6p67_pool67Part0000
    gPool6p67_pool67Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0003 : BasePool := (.leaf ⟨((4295, 4348, -5564),
    (5860, 1439, 5648), (3940, -6880, -2335)), 4, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0004 : BasePool := (.leaf ⟨((7105, 3944, 1508), (1960,
    -5695, 5660), (3740, -4508, -5831)), 4, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0005 : BasePool := (.node gPool6p67_pool67Part0003
    gPool6p67_pool67Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0006 : BasePool := (.node gPool6p67_pool67Part0002
    gPool6p67_pool67Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0007 : BasePool := (.leaf ⟨((-1245, 7290,
    -3690), (8154, 1347, -90), (522, -3654, -7395)), 0, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0008 : BasePool := (.leaf ⟨((-7615, -2920, 1340),
    (-1432, -1, -8140), (2876, -7732, -505)), 1, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0009 : BasePool := (.node gPool6p67_pool67Part0007
    gPool6p67_pool67Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0010 : BasePool := (.leaf ⟨((5831, 5660, 1508),
    (4508, -5695, 3944), (3740, -1960, -7105)), 1, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0011 : BasePool := (.leaf ⟨((-7265, 2428, -3104), (1180,
    -4871, -6572), (-3760, -6220, 3935)), 1, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0012 : BasePool := (.node gPool6p67_pool67Part0010
    gPool6p67_pool67Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0013 : BasePool := (.node gPool6p67_pool67Part0009
    gPool6p67_pool67Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0014 : BasePool := (.node gPool6p67_pool67Part0006
    gPool6p67_pool67Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0015 : BasePool := (.leaf ⟨((-6815,
    580, -4640), (3620, -4537, -5884), (-2960, -6884, 3487)), 1, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0016 : BasePool := (.leaf ⟨((-3415,
    -2320, -7160), (-7312, -841, 3760), (-1784, 7888, -1705)), 2, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0017 : BasePool := (.node gPool6p67_pool67Part0015
    gPool6p67_pool67Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0018 : BasePool := (.leaf ⟨((8095, 1540, -640), (1124,
    -2695, 7732), (1232, -7660, -2849)), 2, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0019 : BasePool := (.leaf ⟨((265,
    -5960, 5720), (-3256, -5335, -5408), (7592, -2080, -2519)), 2, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0020 : BasePool := (.node gPool6p67_pool67Part0018
    gPool6p67_pool67Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0021 : BasePool := (.node gPool6p67_pool67Part0017
    gPool6p67_pool67Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0022 : BasePool := (.leaf ⟨((-5951, 2020, -5368), (-2332,
    6215, 4924), (5240, 5060, -3905)), 2, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0023 : BasePool := (.leaf ⟨((3463, 4900, 5684), (-4900,
    -3265, 5800), (5684, -5800, 1537)), 2, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0024 : BasePool := (.node gPool6p67_pool67Part0022
    gPool6p67_pool67Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0025 : BasePool := (.leaf ⟨((-2615, 7504, -2272), (-7760,
    -2135, 1880), (1120, 2728, 7721)), 2, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0026 : BasePool := (.leaf ⟨((-4295, -5860, 3940), (4124,
    -5825, -4168), (5732, -200, 5951)), 3, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0027 : BasePool := (.node gPool6p67_pool67Part0025
    gPool6p67_pool67Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0028 : BasePool := (.node gPool6p67_pool67Part0024
    gPool6p67_pool67Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0029 : BasePool := (.node gPool6p67_pool67Part0021
    gPool6p67_pool67Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0030 : BasePool := (.node gPool6p67_pool67Part0014
    gPool6p67_pool67Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0031 : BasePool := (.leaf ⟨((-3625, -7400, 640), (7192,
    -3319, 2360), (-1856, 1592,
    7895)), 4, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0032 : BasePool := (.leaf ⟨((2785, 1760, 7580), (7664,
    -2015, -2348), (1348, 7820,
    -2311)), 4, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0033 : BasePool := (.node gPool6p67_pool67Part0031
    gPool6p67_pool67Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0034 : BasePool := (.leaf ⟨((2825, -2360, -7400), (5704,
    5975, 272), (5272,
    -5200, 3671)), 4, 2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0035 : BasePool := (.leaf ⟨((7841, -80, -2612), (1312,
    7265,
    3716), (2260, -3940,
    6905)), 4, 2, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0036 : BasePool := (.node gPool6p67_pool67Part0034
    gPool6p67_pool67Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0037 : BasePool := (.node gPool6p67_pool67Part0033
    gPool6p67_pool67Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0038 : BasePool := (.leaf ⟨((319, 7192, 4060), (-8120,
    1015,
    -1160),
    (-1508, -3944, 7105)), 1, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0039 : BasePool := (.leaf ⟨((2345, 1160, -7840), (3448,
    -7511, -80), (-7136,
    -3248, -2615)), 1, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0040 : BasePool := (.node gPool6p67_pool67Part0038
    gPool6p67_pool67Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0041 : BasePool := (.leaf ⟨((1505, -8068, -976), (2140,
    1351, -7868),
    (7840, 1180, 2335)), 1, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0042 : BasePool := (.leaf ⟨((-6185, 5464, 448), (-3160,
    -4105, 6440), (4480,
    4648, 5161)), 1, 6, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0043 : BasePool := (.node gPool6p67_pool67Part0041
    gPool6p67_pool67Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0044 : BasePool := (.node gPool6p67_pool67Part0040
    gPool6p67_pool67Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0045 : BasePool := (.node gPool6p67_pool67Part0037
    gPool6p67_pool67Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0046 : BasePool := (.leaf ⟨((-3455, 4840, -5740), (56,
    6335,
    5308), (7508, 2180, -2681)), 2, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0047 : BasePool := (.leaf ⟨((-5153, 1420, -6304), (4820,
    6215, -2540),
    (4304, -5260, -4703)), 2, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0048 : BasePool := (.node gPool6p67_pool67Part0046
    gPool6p67_pool67Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0049 : BasePool := (.leaf ⟨((-7175, 4100, 140), (388,
    959,
    -8200),
    (-4084, -7112, -1025)), 4, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0050 : BasePool := (.leaf ⟨((6185, -5120, 1960), (-160,
    2785, 7780),
    (-5480, -5860, 1985)), 4, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0051 : BasePool := (.node gPool6p67_pool67Part0049
    gPool6p67_pool67Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0052 : BasePool := (.node gPool6p67_pool67Part0048
    gPool6p67_pool67Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0053 : BasePool := (.leaf ⟨((2349, 4518, 6510), (-7482,
    3501, 270), (-2610, -5970, 5085)), 0, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0054 : BasePool := (.leaf ⟨((1975, -3200, 7360), (-7808,
    -2519,
    1000), (1856, -7192, -3625)), 1, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0055 : BasePool := (.node gPool6p67_pool67Part0053
    gPool6p67_pool67Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0056 : BasePool := (.leaf ⟨((-263, 1540, 8116), (-8260,
    65,
    -280), (-116, -8120, 1537)), 1, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0057 : BasePool := (.leaf ⟨((-2551, 680, 7832), (-5032,
    6185, -2176),
    (-6040, -5440, -1495)), 1, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0058 : BasePool := (.node gPool6p67_pool67Part0056
    gPool6p67_pool67Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0059 : BasePool := (.node gPool6p67_pool67Part0055
    gPool6p67_pool67Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0060 : BasePool := (.node gPool6p67_pool67Part0052
    gPool6p67_pool67Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0061 : BasePool := (.node gPool6p67_pool67Part0045
    gPool6p67_pool67Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0062 : BasePool := (.node gPool6p67_pool67Part0030
    gPool6p67_pool67Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0063 : BasePool := (.leaf ⟨((-385,
    3080, 7660), (7592, -2881, 1540), (3244, 7108, -2695)), 2, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0064 : BasePool := (.leaf ⟨((5975, -2360,
    -5200), (5704, 2825, 5272), (272, -7400, 3671)), 3, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0065 : BasePool := (.node gPool6p67_pool67Part0063
    gPool6p67_pool67Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0066 : BasePool := (.leaf ⟨((6185, -2720,
    -4760), (-3808, 3031, -6680), (3944, 7192, 1015)), 4, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0067 : BasePool := (.leaf ⟨((-6919, -4292, 1420),
    (3620, -6815, -2960), (2708, -1856, 7585)), 4, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0068 : BasePool := (.node gPool6p67_pool67Part0066
    gPool6p67_pool67Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0069 : BasePool := (.node gPool6p67_pool67Part0065
    gPool6p67_pool67Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0070 : BasePool := (.leaf ⟨((3361,
    6752, 3380), (3760, -4705, 5660), (6548, -764, -4985)), 4, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0071 : BasePool := (.leaf ⟨((-2849, 1232,
    -7660), (-640, 8095, 1540), (7732, 1124, -2695)), 4, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0072 : BasePool := (.node gPool6p67_pool67Part0070
    gPool6p67_pool67Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0073 : BasePool := (.leaf ⟨((-575, 7064,
    -4252), (2360, 4225, 6700), (7900, -748, -2311)), 4, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0074 : BasePool := (.leaf ⟨((4985, -692, 6556),
    (-4780, 5281, 4192), (-4540, -6320, 2785)), 4, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0075 : BasePool := (.node gPool6p67_pool67Part0073
    gPool6p67_pool67Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0076 : BasePool := (.node gPool6p67_pool67Part0072
    gPool6p67_pool67Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0077 : BasePool := (.node gPool6p67_pool67Part0069
    gPool6p67_pool67Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0078 : BasePool := (.leaf ⟨((265, -8152, 1336), (4120,
    1289,
    7048), (-7160, 440, 4105)), 3, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0079 : BasePool := (.leaf ⟨((1805,
    -5510, -5890), (3002, 6061, -4750), (7486, -1102, 3325)), 3, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0080 : BasePool := (.node gPool6p67_pool67Part0078
    gPool6p67_pool67Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0081 : BasePool := (.leaf ⟨((5795,
    5662, 1634), (5890, -5491, -1862), (-190, 2470, -7885)), 3, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0082 : BasePool := (.leaf ⟨((-4365, 5970,
    -3690), (-3006, -5517, -5370), (-6342, -1494, 5085)), 0, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0083 : BasePool := (.node gPool6p67_pool67Part0081
    gPool6p67_pool67Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0084 : BasePool := (.node gPool6p67_pool67Part0080
    gPool6p67_pool67Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0085 : BasePool := (.leaf ⟨((4319, -308, 7040), (6380,
    -3335, -4060), (2992, 7556, -1505)), 3, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0086 : BasePool := (.leaf ⟨((-3415, -2960, -6920),
    (-7120,
    -1193, 4024), (-2440, 7624, -2057)), 4, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0087 : BasePool := (.node gPool6p67_pool67Part0085
    gPool6p67_pool67Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0088 : BasePool := (.leaf ⟨((-6185, 5440, -680), (-2176,
    -1495, 7832), (5032, 6040, 2551)), 1, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0089 : BasePool := (.leaf ⟨((-3415, -6520, 3760), (-4232,
    -1751, -6880), (6224, -4768, -2615)), 2, 1, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0090 : BasePool := (.node gPool6p67_pool67Part0088
    gPool6p67_pool67Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0091 : BasePool := (.node gPool6p67_pool67Part0087
    gPool6p67_pool67Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0092 : BasePool := (.node gPool6p67_pool67Part0084
    gPool6p67_pool67Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0093 : BasePool := (.node gPool6p67_pool67Part0077
    gPool6p67_pool67Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0094 : BasePool := (.leaf ⟨((4871, 2428, -6220), (1180,
    7265, 3760), (6572, -3104,
    3935)), 3, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0095 : BasePool := (.leaf ⟨((-2465, 116, 7888), (-7540,
    -2465, -2320), (2320, -7888, 841)),
    3, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0096 : BasePool := (.node gPool6p67_pool67Part0094
    gPool6p67_pool67Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0097 : BasePool := (.leaf ⟨((3335, 7540, -580), (580,
    377,
    8236), (7540, -3364, -377)), 3,
    5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0098 : BasePool := (.leaf ⟨((3335, -7540, 580), (-580,
    377,
    8236), (-7540, -3364, -377)), 2, 5, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0099 : BasePool := (.node gPool6p67_pool67Part0097
    gPool6p67_pool67Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0100 : BasePool := (.node gPool6p67_pool67Part0096
    gPool6p67_pool67Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0101 : BasePool := (.leaf ⟨((-2465, -116, -7888), (7540,
    -2465, -2320), (-2320, -7888, 841)),
    2, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0102 : BasePool := (.leaf ⟨((-545, -3760, 7340), (8240,
    55,
    640), (-340, 7360, 3745)), 4, 0, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0103 : BasePool := (.node gPool6p67_pool67Part0101
    gPool6p67_pool67Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0104 : BasePool := (.leaf ⟨((-5085, 5970, 2610), (270,
    3501,
    -7482), (-6510, -4518, -2349)), 0, 5,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0105 : BasePool := (.leaf ⟨((-3625, 4640, -5800), (-7360,
    -1375, 3500), (1000, 6700, 4735)), 1, 0, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0106 : BasePool := (.node gPool6p67_pool67Part0104
    gPool6p67_pool67Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0107 : BasePool := (.node gPool6p67_pool67Part0103
    gPool6p67_pool67Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0108 : BasePool := (.node gPool6p67_pool67Part0100
    gPool6p67_pool67Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0109 : BasePool := (.leaf ⟨((6185, 5120, -1960), (160,
    2785,
    7780), (5480, -5860,
    1985)), 1, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0110 : BasePool := (.leaf ⟨((-1015, -1160, -8120),
    (-6680,
    4865, 140), (4760, 6580,
    -1535)), 4, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0111 : BasePool := (.node gPool6p67_pool67Part0109
    gPool6p67_pool67Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0112 : BasePool := (.leaf ⟨((7155, 1494, -3858), (3210,
    -6867, 3294), (-2610,
    -4350, -6525)), 0, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0113 : BasePool := (.leaf ⟨((3385, 6748, 3364), (-6020,
    4639, -3248), (-4540,
    -1120, 6815)), 1, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0114 : BasePool := (.node gPool6p67_pool67Part0112
    gPool6p67_pool67Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0115 : BasePool := (.node gPool6p67_pool67Part0111
    gPool6p67_pool67Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0116 : BasePool := (.leaf ⟨((-6815, 2320, 4060), (4480,
    1183, 6844),
    (1340, 7844, -2233)), 1, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0117 : BasePool := (.leaf ⟨((-1985, 868, -7976), (-7780,
    1799, 2132), (1960,
    8020, 385)), 1, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0118 : BasePool := (.node gPool6p67_pool67Part0116
    gPool6p67_pool67Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0119 : BasePool := (.leaf ⟨((2015, 4400, -6700), (1760,
    6497, 4796), (7820,
    -2596, 647)), 1, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0120 : BasePool := (.leaf ⟨((-5215, 5120, -3860), (5488,
    991, -6100), (-3316, -6412,
    -4025)), 2, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0121 : BasePool := (.node gPool6p67_pool67Part0119
    gPool6p67_pool67Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0122 : BasePool := (.node gPool6p67_pool67Part0118
    gPool6p67_pool67Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0123 : BasePool := (.node gPool6p67_pool67Part0115
    gPool6p67_pool67Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0124 : BasePool := (.node gPool6p67_pool67Part0108
    gPool6p67_pool67Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0125 : BasePool := (.node gPool6p67_pool67Part0093
    gPool6p67_pool67Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0126 : BasePool := (.node gPool6p67_pool67Part0062
    gPool6p67_pool67Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0127 : BasePool := (.leaf ⟨((-6185, -4760,
    2720), (-4760, 6697, 896), (-2720, -896, -7753)), 2, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0128 : BasePool := (.leaf ⟨((-2615, -6320, 4640),
    (3760, -5303, -5104), (6880, 496, 4553)), 2, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0129 : BasePool := (.node gPool6p67_pool67Part0127
    gPool6p67_pool67Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0130 : BasePool := (.leaf ⟨((-65, 1540, 8120),
    (-8260, 263, -116), (-280, -8116, 1537)), 2, 5, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0131 : BasePool := (.leaf ⟨((2815, 3916, -6712), (-5260,
    6215, 1420), (5720, 3788, 4609)), 2, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0132 : BasePool := (.node gPool6p67_pool67Part0130
    gPool6p67_pool67Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0133 : BasePool := (.node gPool6p67_pool67Part0129
    gPool6p67_pool67Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0134 : BasePool := (.leaf ⟨((2425, -4628, 6404),
    (5300, 5921, 2272), (-5860, 3440, 4705)), 2, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0135 : BasePool := (.leaf ⟨((-2785, 580, 7760), (-2332,
    7801, -1420), (-7424, -2668, -2465)), 3, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0136 : BasePool := (.node gPool6p67_pool67Part0134
    gPool6p67_pool67Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0137 : BasePool := (.leaf ⟨((-5953, 5704, -580),
    (2696, 2047, -7540), (-5060, -5620, -3335)), 3, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0138 : BasePool := (.leaf ⟨((2135, 7984, -88), (6160,
    -1705, -5240), (-5080, 1288, -6391)), 3, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0139 : BasePool := (.node gPool6p67_pool67Part0137
    gPool6p67_pool67Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0140 : BasePool := (.node gPool6p67_pool67Part0136
    gPool6p67_pool67Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0141 : BasePool := (.node gPool6p67_pool67Part0133
    gPool6p67_pool67Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0142 : BasePool := (.leaf ⟨((-2615,
    6320, -4640), (-3760, -5303, -5104), (-6880, 496, 4553)), 3, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0143 : BasePool := (.leaf ⟨((2815, -3916,
    6712), (5260, 6215, 1420), (-5720, 3788, 4609)), 3, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0144 : BasePool := (.node gPool6p67_pool67Part0142
    gPool6p67_pool67Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0145 : BasePool := (.leaf ⟨((-575, -8200,
    860), (-8168, 449, -1180), (1124, -932, -8135)), 4, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0146 : BasePool := (.leaf ⟨((5641, -88, -6040),
    (1240, 8105, 1040), (5912, -1616, 5545)), 4, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0147 : BasePool := (.node gPool6p67_pool67Part0145
    gPool6p67_pool67Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0148 : BasePool := (.node gPool6p67_pool67Part0144
    gPool6p67_pool67Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0149 : BasePool := (.leaf ⟨((5335, -328,
    -6304), (-4280, 5879, -3928), (4640, 5800, 3625)), 4, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0150 : BasePool := (.leaf ⟨((-1985, -868, 7976),
    (7780, 1799, 2132), (-1960, 8020, 385)), 4, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0151 : BasePool := (.node gPool6p67_pool67Part0149
    gPool6p67_pool67Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0152 : BasePool := (.leaf ⟨((3385, 7244, -2092),
    (6740, -3935, -2720), (-3380, -592, -7519)), 4, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0153 : BasePool := (.leaf ⟨((-2785, 1348, -7664),
    (7580, 2311, -2348), (1760, -7820, -2015)), 4, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0154 : BasePool := (.node gPool6p67_pool67Part0152
    gPool6p67_pool67Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0155 : BasePool := (.node gPool6p67_pool67Part0151
    gPool6p67_pool67Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0156 : BasePool := (.node gPool6p67_pool67Part0148
    gPool6p67_pool67Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0157 : BasePool := (.node gPool6p67_pool67Part0141
    gPool6p67_pool67Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0158 : BasePool := (.leaf ⟨((4295, 5564, 4348), (-3940,
    -2335, 6880), (5860, -5648, 1439)), 2, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0159 : BasePool := (.leaf ⟨((185, -3380, -7540), (-3380,
    -6913, 3016), (-7540, 3016, -1537)), 3, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0160 : BasePool := (.node gPool6p67_pool67Part0158
    gPool6p67_pool67Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0161 : BasePool := (.leaf ⟨((-2755, -1102, 7714), (-190,
    8189, 1102), (-7790, 190, -2755)), 2, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0162 : BasePool := (.leaf ⟨((7175, -2572, -3196), (3500,
    479, 7472), (-2140, -7840, 1505)), 1, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0163 : BasePool := (.node gPool6p67_pool67Part0161
    gPool6p67_pool67Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0164 : BasePool := (.node gPool6p67_pool67Part0160
    gPool6p67_pool67Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0165 : BasePool := (.leaf ⟨((6905, -3676, -2668), (-860,
    -5825, 5800), (-4460, -4568, -5249)), 1, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0166 : BasePool := (.leaf ⟨((-575, 5800, -5860), (8200,
    1015, 200), (860, -5800, -5825)), 2, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0167 : BasePool := (.node gPool6p67_pool67Part0165
    gPool6p67_pool67Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0168 : BasePool := (.leaf ⟨((55, 3632, -7424), (-8240,
    599,
    232), (640, 7400, 3625)), 3, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0169 : BasePool := (.leaf ⟨((1015, -7192, 3944), (6680,
    3031, 3808), (-4760, 2720, 6185)), 4, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0170 : BasePool := (.node gPool6p67_pool67Part0168
    gPool6p67_pool67Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0171 : BasePool := (.node gPool6p67_pool67Part0167
    gPool6p67_pool67Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0172 : BasePool := (.node gPool6p67_pool67Part0164
    gPool6p67_pool67Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0173 : BasePool := (.leaf ⟨((-5565, 6030, -990), (-6066,
    -5613, -90), (-738, 666, 8205)), 0, 1, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0174 : BasePool := (.leaf ⟨((-2687, 6184, 4780), (7816,
    2113, 1660), (20, 5060, -6535)), 1, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0175 : BasePool := (.node gPool6p67_pool67Part0173
    gPool6p67_pool67Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0176 : BasePool := (.leaf ⟨((-5975, -4400, 3640), (-1232,
    -4151, -7040), (5576, -5632, 2345)), 1, 1, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0177 : BasePool := (.leaf ⟨((-4703, 6796, -80), (-5996,
    -4103, 3940), (3200, 2300, 7265)), 1, 1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0178 : BasePool := (.node gPool6p67_pool67Part0176
    gPool6p67_pool67Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0179 : BasePool := (.node gPool6p67_pool67Part0175
    gPool6p67_pool67Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0180 : BasePool := (.leaf ⟨((-8033, -944, -1700), (1856,
    -1567, -7900), (580, -8060, 1735)), 1, 1,
    19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0181 : BasePool := (.leaf ⟨((4553, -6160, 3104), (-2320,
    2135, 7640), (-6496, -5080, -553)), 1, 2, 6,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0182 : BasePool := (.node gPool6p67_pool67Part0180
    gPool6p67_pool67Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0183 : BasePool := (.leaf ⟨((-5887, 4760, -3316), (-5800,
    -4735, 3500), (116, 4820, 6713)), 1, 2,
    11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0184 : BasePool := (.leaf ⟨((-1663, 6380, -4984), (7340,
    3335, 1820), (3416, -4060, -6337)), 1, 2, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0185 : BasePool := (.node gPool6p67_pool67Part0183
    gPool6p67_pool67Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0186 : BasePool := (.node gPool6p67_pool67Part0182
    gPool6p67_pool67Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0187 : BasePool := (.node gPool6p67_pool67Part0179
    gPool6p67_pool67Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0188 : BasePool := (.node gPool6p67_pool67Part0172
    gPool6p67_pool67Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0189 : BasePool := (.node gPool6p67_pool67Part0157
    gPool6p67_pool67Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0190 : BasePool := (.leaf ⟨((-3935, -3104, -6572),
    (-3760,
    7265,
    -1180), (6220, 2428, -4871)), 1, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0191 : BasePool := (.leaf ⟨((-6815, -4388, -1616), (-580,
    -2041,
    7988), (-4640, 6700, 1375)), 1, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0192 : BasePool := (.node gPool6p67_pool67Part0190
    gPool6p67_pool67Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0193 : BasePool := (.leaf ⟨((1663, -3416, 7340), (-4984,
    -6337, -1820), (6380, -4060, -3335)), 2, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0194 : BasePool := (.leaf ⟨((4025, 3316, -6412), (3860,
    5215, 5120), (6100, -5488, 991)), 3, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0195 : BasePool := (.node gPool6p67_pool67Part0193
    gPool6p67_pool67Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0196 : BasePool := (.node gPool6p67_pool67Part0192
    gPool6p67_pool67Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0197 : BasePool := (.leaf ⟨((1663, 3284, 7400),
    (8084, -263, -1700), (-440, 7580, -3265)), 4, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0198 : BasePool := (.leaf ⟨((1337, -1484, 8020), (4084,
    -6913, -1960), (7060, 4280, -385)), 4, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0199 : BasePool := (.node gPool6p67_pool67Part0197
    gPool6p67_pool67Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0200 : BasePool := (.leaf ⟨((4031, 4540, 5608), (4292,
    3655, -6044), (-5800, 5860, -575)), 4, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0201 : BasePool := (.leaf ⟨((-7265, -3940, 80), (2300,
    -4103,
    6796), (-3200, 5996, 4703)), 4, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0202 : BasePool := (.node gPool6p67_pool67Part0200
    gPool6p67_pool67Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0203 : BasePool := (.node gPool6p67_pool67Part0199
    gPool6p67_pool67Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0204 : BasePool := (.node gPool6p67_pool67Part0196
    gPool6p67_pool67Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0205 : BasePool := (.leaf ⟨((-6815, -4672,
    -196), (2320, -3679, 7028), (-4060, 5740, 4345)), 4, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0206 : BasePool := (.leaf ⟨((-2345, 5576, -5632),
    (-3640, -5975, -4400), (-7040, 1232, 4151)), 4, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0207 : BasePool := (.node gPool6p67_pool67Part0205
    gPool6p67_pool67Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0208 : BasePool := (.leaf ⟨((-1535, -4984,
    -6412), (-4760, -4735, 4820), (-6580, 4588, -1991)), 4, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0209 : BasePool := (.leaf ⟨((-5945, -5684,
    -812), (-4060, 3335, 6380), (-4060, 4988, -5191)), 1, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0210 : BasePool := (.node gPool6p67_pool67Part0208
    gPool6p67_pool67Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0211 : BasePool := (.node gPool6p67_pool67Part0207
    gPool6p67_pool67Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0212 : BasePool := (.leaf ⟨((5369, 892, -6220), (-1540,
    -7745, -2440), (-6092, 2744, -4865)), 3, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0213 : BasePool := (.leaf ⟨((7585, -3220, 640), (-140,
    -1927, -8036), (3280, 7364, -1823)), 3, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0214 : BasePool := (.node gPool6p67_pool67Part0212
    gPool6p67_pool67Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0215 : BasePool := (.leaf ⟨((505, 7316, -3812), (4460,
    -3455, -6040), (-6940, -1688, -4159)), 3, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0216 : BasePool := (.leaf ⟨((-8163, 666, -1110), (-1110,
    45,
    8190), (666, 8238, 45)), 0, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0217 : BasePool := (.node gPool6p67_pool67Part0215
    gPool6p67_pool67Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0218 : BasePool := (.node gPool6p67_pool67Part0214
    gPool6p67_pool67Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0219 : BasePool := (.node gPool6p67_pool67Part0211
    gPool6p67_pool67Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0220 : BasePool := (.node gPool6p67_pool67Part0204
    gPool6p67_pool67Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0221 : BasePool := (.leaf ⟨((65, -8008, -2044), (8120,
    -319,
    1508), (-1540, -2020, 7865)),
    1, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0222 : BasePool := (.leaf ⟨((7255, 3248, 2264), (-3440,
    7511, 248), (-1960, -1160, 7945)), 4, 5, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0223 : BasePool := (.node gPool6p67_pool67Part0221
    gPool6p67_pool67Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0224 : BasePool := (.leaf ⟨((-545, 3760, -7340), (-8240,
    55,
    640), (340, 7360, 3745)), 1, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0225 : BasePool := (.leaf ⟨((-1015, 1160, 8120), (6680,
    4865, 140), (-4760, 6580, -1535)), 1, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0226 : BasePool := (.node gPool6p67_pool67Part0224
    gPool6p67_pool67Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0227 : BasePool := (.node gPool6p67_pool67Part0223
    gPool6p67_pool67Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0228 : BasePool := (.leaf ⟨((4025, 1388, -7084), (6100,
    -4991, 2488), (-3860, -6440, -3455)), 1, 6, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0229 : BasePool := (.leaf ⟨((589, 8170, -1102), (-2698,
    1235, 7714), (7790, -190, 2755)), 2, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0230 : BasePool := (.node gPool6p67_pool67Part0228
    gPool6p67_pool67Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0231 : BasePool := (.leaf ⟨((-4865, 4340, -5080), (-1780,
    5215, 6160), (6440, 4720, -2135)), 4, 0, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0232 : BasePool := (.leaf ⟨((-8163, 1266, 270), (990,
    4995,
    6510), (834, 6462, -5085)), 0, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0233 : BasePool := (.node gPool6p67_pool67Part0231
    gPool6p67_pool67Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0234 : BasePool := (.node gPool6p67_pool67Part0230
    gPool6p67_pool67Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0235 : BasePool := (.node gPool6p67_pool67Part0227
    gPool6p67_pool67Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0236 : BasePool := (.leaf ⟨((3885, 4158, -5994), (4590,
    3885, 5670), (5670, -5994, -483)),
    0, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0237 : BasePool := (.leaf ⟨((3265, -5800, 4900), (7400,
    3625, -640), (-1700, 4640, 6625)), 3, 0,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0238 : BasePool := (.node gPool6p67_pool67Part0236
    gPool6p67_pool67Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0239 : BasePool := (.leaf ⟨((-2541, -3510, 7038), (7830,
    -435, 2610), (-738, 7470, 3459)), 0, 3,
    1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0240 : BasePool := (.leaf ⟨((7875, -1650, -1890), (-2466,
    -6237, -4830), (-462, 5166, -6435)), 0, 4, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0241 : BasePool := (.node gPool6p67_pool67Part0239
    gPool6p67_pool67Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0242 : BasePool := (.node gPool6p67_pool67Part0238
    gPool6p67_pool67Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0243 : BasePool := (.leaf ⟨((-4995, -5802, 3114), (4410,
    -45, 6990), (-4890, 5886, 3123)),
    0, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0244 : BasePool := (.leaf ⟨((5085, -1494, 6342), (5370,
    5517, -3006), (-3690, 5970, 4365)), 0, 6,
    8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0245 : BasePool := (.node gPool6p67_pool67Part0243
    gPool6p67_pool67Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0246 : BasePool := (.leaf ⟨((1725, -8082, 126), (-2610,
    -435, 7830), (-7650, -1674, -2643)), 0,
    6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0247 : BasePool := (.leaf ⟨((435, 7470, -3510), (2610,
    -3459, -7038), (-7830, -738, -2541)), 0, 6,
    18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0248 : BasePool := (.node gPool6p67_pool67Part0246
    gPool6p67_pool67Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0249 : BasePool := (.node gPool6p67_pool67Part0245
    gPool6p67_pool67Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0250 : BasePool := (.node gPool6p67_pool67Part0242
    gPool6p67_pool67Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0251 : BasePool := (.node gPool6p67_pool67Part0235
    gPool6p67_pool67Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0252 : BasePool := (.node gPool6p67_pool67Part0220
    gPool6p67_pool67Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0253 : BasePool := (.node gPool6p67_pool67Part0189
    gPool6p67_pool67Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0254 : BasePool := (.node gPool6p67_pool67Part0126
    gPool6p67_pool67Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0255 : BasePool := (.leaf ⟨((-189, 7098, 4230),
    (3402, -3789, 6510), (7530, 1890, -2835)), 0, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0256 : BasePool := (.leaf ⟨((-861, 7290, 3798), (7830,
    -435, 2610), (2502, 3870, -6861)), 0, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0257 : BasePool := (.node gPool6p67_pool67Part0255
    gPool6p67_pool67Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0258 : BasePool := (.leaf ⟨((5569, 5992, 1180), (-4120,
    4865, -5260), (-4508, 2956, 6265)), 1, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0259 : BasePool := (.leaf ⟨((4169, -6208, -3520), (-3520,
    -5335, 5240), (-6208, -1144, -5335)), 1, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0260 : BasePool := (.node gPool6p67_pool67Part0258
    gPool6p67_pool67Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0261 : BasePool := (.node gPool6p67_pool67Part0257
    gPool6p67_pool67Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0262 : BasePool := (.leaf ⟨((-3625, 4640,
    -5800), (-6304, -5335, -328), (-3928, 4280, 5879)), 1, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0263 : BasePool := (.leaf ⟨((2111, 6500,
    -4648), (-6748, 4025, 2564), (4280, 3140, 6335)), 1, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0264 : BasePool := (.node gPool6p67_pool67Part0262
    gPool6p67_pool67Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0265 : BasePool := (.leaf ⟨((-7255, 3440,
    -1960), (1264, -1865, -7952), (-3752, -7280, 1111)), 1, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0266 : BasePool := (.leaf ⟨((1193, -7120,
    -4024), (-2960, 3415, -6920), (7624, 2440, -2057)), 1, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0267 : BasePool := (.node gPool6p67_pool67Part0265
    gPool6p67_pool67Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0268 : BasePool := (.node gPool6p67_pool67Part0264
    gPool6p67_pool67Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0269 : BasePool := (.node gPool6p67_pool67Part0261
    gPool6p67_pool67Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0270 : BasePool := (.leaf ⟨((71, 8060, -1828), (5828,
    -1345,
    -5704), (-5860, -1240, -5695)), 1, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0271 : BasePool := (.leaf ⟨((-3233, 6880, 3244), (-2320,
    2465, -7540), (-7244, -3860, 967)), 1, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0272 : BasePool := (.node gPool6p67_pool67Part0270
    gPool6p67_pool67Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0273 : BasePool := (.leaf ⟨((-2815, 5720, -5260), (-6712,
    -4609, -1420), (-3916, 3788, 6215)), 1, 4, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0274 : BasePool := (.leaf ⟨((-2465, 1420, -7760), (2668,
    7801, 580), (7424, -2332, -2785)), 1, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0275 : BasePool := (.node gPool6p67_pool67Part0273
    gPool6p67_pool67Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0276 : BasePool := (.node gPool6p67_pool67Part0272
    gPool6p67_pool67Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0277 : BasePool := (.leaf ⟨((97, 7804, -2720), (4196,
    2297,
    6740), (7120, -1460, -3935)), 1, 4, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0278 : BasePool := (.leaf ⟨((-6905, 3364, 3052), (1340,
    6815, -4480), (-4340, -3248, -6239)), 1, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0279 : BasePool := (.node gPool6p67_pool67Part0277
    gPool6p67_pool67Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0280 : BasePool := (.leaf ⟨((-1735, 7340, 3380), (-6100,
    -3457, 4376), (5300, -1576, 6143)), 1, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0281 : BasePool := (.leaf ⟨((7105, -3944, -1508), (-1960,
    -5695, 5660), (-3740, -4508, -5831)), 1, 6, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0282 : BasePool := (.node gPool6p67_pool67Part0280
    gPool6p67_pool67Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0283 : BasePool := (.node gPool6p67_pool67Part0279
    gPool6p67_pool67Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0284 : BasePool := (.node gPool6p67_pool67Part0276
    gPool6p67_pool67Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0285 : BasePool := (.node gPool6p67_pool67Part0269
    gPool6p67_pool67Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0286 : BasePool := (.leaf ⟨((4823, -6136, -2720), (6664,
    4777, 1040), (800,
    -2800, 7735)), 2, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0287 : BasePool := (.leaf ⟨((5945, 140, 5740), (5684,
    1025,
    -5912), (-812, 8200,
    641)), 2, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0288 : BasePool := (.node gPool6p67_pool67Part0286
    gPool6p67_pool67Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0289 : BasePool := (.leaf ⟨((2233, 7660, 2156), (-6380,
    385,
    5240), (4756, -3080,
    6017)), 2, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0290 : BasePool := (.leaf ⟨((-4031, -7160, -892), (7192,
    -3905, -1156), (580, -1340,
    8135)), 2, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0291 : BasePool := (.node gPool6p67_pool67Part0289
    gPool6p67_pool67Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0292 : BasePool := (.node gPool6p67_pool67Part0288
    gPool6p67_pool67Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0293 : BasePool := (.leaf ⟨((2015, -7540, -2720), (3284,
    3335, -6812),
    (7312, 580, 3809)), 2, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0294 : BasePool := (.leaf ⟨((-1495, 6440, 4960), (7976,
    2135, -368), (-1568,
    4720, -6601)), 2, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0295 : BasePool := (.node gPool6p67_pool67Part0293
    gPool6p67_pool67Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0296 : BasePool := (.leaf ⟨((1609, -8000, -1312), (4288,
    1975, -6784),
    (6880, 640, 4535)), 2, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0297 : BasePool := (.leaf ⟨((3871, -6500, -3328), (-572,
    -4025, 7196), (-7280,
    -3140, -2335)), 2, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0298 : BasePool := (.node gPool6p67_pool67Part0296
    gPool6p67_pool67Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0299 : BasePool := (.node gPool6p67_pool67Part0295
    gPool6p67_pool67Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0300 : BasePool := (.node gPool6p67_pool67Part0292
    gPool6p67_pool67Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0301 : BasePool := (.leaf ⟨((1537, 7540, -3016), (-7540,
    185, -3380), (-3016, 3380, 6913)), 2, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0302 : BasePool := (.leaf ⟨((5855, -5740, -1040), (5684,
    5945,
    -812), (1312, -140, 8159)), 2, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0303 : BasePool := (.node gPool6p67_pool67Part0301
    gPool6p67_pool67Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0304 : BasePool := (.leaf ⟨((-2233, -7900, -956), (-4060,
    1985, -6920), (6844, -1400, -4417)), 2, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0305 : BasePool := (.leaf ⟨((-2335, 6980, 3760), (-7708,
    -1081, -2780), (-1856, -4292, 6815)), 2, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0306 : BasePool := (.node gPool6p67_pool67Part0304
    gPool6p67_pool67Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0307 : BasePool := (.node gPool6p67_pool67Part0303
    gPool6p67_pool67Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0308 : BasePool := (.leaf ⟨((2345, 7040,
    3640), (5632, -4151, 4400), (5576, 1232, -5975)), 2, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0309 : BasePool := (.leaf ⟨((7295, -2260, 3160),
    (2668, 7801, -580), (-2824, 1532, 7615)), 2, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0310 : BasePool := (.node gPool6p67_pool67Part0308
    gPool6p67_pool67Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0311 : BasePool := (.leaf ⟨((6217, -1856, 5120),
    (1856, -6583, -4640), (5120, 4640, -4535)), 2, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0312 : BasePool := (.leaf ⟨((-1025, 8200, 140), (7112,
    959, -4100), (-4084, -388, -7175)), 2, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0313 : BasePool := (.node gPool6p67_pool67Part0311
    gPool6p67_pool67Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0314 : BasePool := (.node gPool6p67_pool67Part0310
    gPool6p67_pool67Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0315 : BasePool := (.node gPool6p67_pool67Part0307
    gPool6p67_pool67Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0316 : BasePool := (.node gPool6p67_pool67Part0300
    gPool6p67_pool67Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0317 : BasePool := (.node gPool6p67_pool67Part0285
    gPool6p67_pool67Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0318 : BasePool := (.leaf ⟨((4729, 6028, -3100), (-1420,
    -2815, -7640), (-6628, 4904, -575)), 2, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0319 : BasePool := (.leaf ⟨((-3935, -6572, 3104), (6220,
    -4871, -2428), (3760, 1180, 7265)), 2, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0320 : BasePool := (.node gPool6p67_pool67Part0318
    gPool6p67_pool67Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0321 : BasePool := (.leaf ⟨((385, -7976, 2132), (-1960,
    1985, 7780), (-8020, -868, -1799)), 2, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0322 : BasePool := (.leaf ⟨((-5545, 5912, -1616), (6040,
    5641, -88), (1040, -1240, -8105)), 2, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0323 : BasePool := (.node gPool6p67_pool67Part0321
    gPool6p67_pool67Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0324 : BasePool := (.node gPool6p67_pool67Part0320
    gPool6p67_pool67Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0325 : BasePool := (.leaf ⟨((-4865, 5428, 3896), (-6580,
    -4729, -1628), (1160, -4060, 7105)), 2, 6,
    6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0326 : BasePool := (.leaf ⟨((-4295, -6668, 2324), (-7060,
    4001, -1568), (140, -2800, -7775)), 2, 6, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0327 : BasePool := (.node gPool6p67_pool67Part0325
    gPool6p67_pool67Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0328 : BasePool := (.leaf ⟨((4729, 6572, 1660), (-6700,
    4225, 2360), (1028, -2696, 7745)), 3, 1, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0329 : BasePool := (.leaf ⟨((-673, 8236, -160), (2764,
    377,
    7780), (7760, 580, -2785)), 3, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0330 : BasePool := (.node gPool6p67_pool67Part0328
    gPool6p67_pool67Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0331 : BasePool := (.node gPool6p67_pool67Part0327
    gPool6p67_pool67Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0332 : BasePool := (.node gPool6p67_pool67Part0324
    gPool6p67_pool67Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0333 : BasePool := (.leaf ⟨((3529, 7472, 160), (-7120,
    3415,
    -2440), (-2272, 904, 7895)), 3,
    1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0334 : BasePool := (.leaf ⟨((-1415, 6380, -5060), (2068,
    5249, 6040), (7876, -232, -2495)), 3, 1, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0335 : BasePool := (.node gPool6p67_pool67Part0333
    gPool6p67_pool67Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0336 : BasePool := (.leaf ⟨((-6719, 4808, 220), (1000,
    1025,
    8140), (4708, 6644, -1415)), 3, 1, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0337 : BasePool := (.leaf ⟨((-1751, -6520, 4768), (-4232,
    -3415, -6224), (6880, -3760, -2615)), 3, 3, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0338 : BasePool := (.node gPool6p67_pool67Part0336
    gPool6p67_pool67Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0339 : BasePool := (.node gPool6p67_pool67Part0335
    gPool6p67_pool67Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0340 : BasePool := (.leaf ⟨((3017, 4480, -6256), (-5120,
    6185, 1960), (5744, 3160, 5033)),
    3, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0341 : BasePool := (.leaf ⟨((-4873, 6280, 2264), (5240,
    5335, -3520), (-4136, -640, -7127)), 3, 3,
    2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0342 : BasePool := (.node gPool6p67_pool67Part0340
    gPool6p67_pool67Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0343 : BasePool := (.leaf ⟨((-959, -6520, -4988), (-3512,
    4865, -5684), (7420, 1460, -3335)), 3,
    3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0344 : BasePool := (.leaf ⟨((-3335, -7540, 580), (3284,
    -2015, -7312), (6812, -2720, 3809)), 3, 3, 4,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0345 : BasePool := (.node gPool6p67_pool67Part0343
    gPool6p67_pool67Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0346 : BasePool := (.node gPool6p67_pool67Part0342
    gPool6p67_pool67Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0347 : BasePool := (.node gPool6p67_pool67Part0339
    gPool6p67_pool67Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0348 : BasePool := (.node gPool6p67_pool67Part0332
    gPool6p67_pool67Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0349 : BasePool := (.leaf ⟨((-7609, 3220, 212), (3188,
    7585,
    -784), (-500,
    -640, -8225)), 3, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0350 : BasePool := (.leaf ⟨((-3745, -7340, -640), (5684,
    -3335, 4988), (-4688, 1820,
    6559)), 3, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0351 : BasePool := (.node gPool6p67_pool67Part0349
    gPool6p67_pool67Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0352 : BasePool := (.leaf ⟨((833, 7420, -3544), (-4540,
    3385, 6020), (6856, 1340,
    4417)), 3, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0353 : BasePool := (.leaf ⟨((1505, 7840, -2140), (-976,
    2335, 7868), (8068, -1180, 1351)),
    3, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0354 : BasePool := (.node gPool6p67_pool67Part0352
    gPool6p67_pool67Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0355 : BasePool := (.node gPool6p67_pool67Part0351
    gPool6p67_pool67Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0356 : BasePool := (.leaf ⟨((1865, 3760, -7120), (-1616,
    -6985, -4112), (-7888,
    2320, -841)), 3, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0357 : BasePool := (.leaf ⟨((3839, -5480, -4852), (5048,
    -1985, 6236), (-5300, -5860,
    2425)), 3, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0358 : BasePool := (.node gPool6p67_pool67Part0356
    gPool6p67_pool67Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0359 : BasePool := (.leaf ⟨((-185, 5660, -6020), (-2524,
    5695, 5432), (7868, 1960,
    1601)), 3, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0360 : BasePool := (.leaf ⟨((1537, 5684, 5800), (-5516,
    5063, -3500), (-5960, -3220,
    4735)), 3, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0361 : BasePool := (.node gPool6p67_pool67Part0359
    gPool6p67_pool67Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0362 : BasePool := (.node gPool6p67_pool67Part0358
    gPool6p67_pool67Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0363 : BasePool := (.node gPool6p67_pool67Part0355
    gPool6p67_pool67Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0364 : BasePool := (.leaf ⟨((-6265, 2956, 4508), (-5260,
    -4865,
    -4120), (1180, -5992, 5569)), 3, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0365 : BasePool := (.leaf ⟨((-1535, -7756, -2408), (140,
    2425,
    -7900), (8120, -1508, -319)), 3, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0366 : BasePool := (.node gPool6p67_pool67Part0364
    gPool6p67_pool67Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0367 : BasePool := (.leaf ⟨((2785, -5008, 5956), (3520,
    -4831,
    -5708), (6940, 4460, 505)), 3, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0368 : BasePool := (.leaf ⟨((65, 2044, -8008), (1540,
    7865,
    2020),
    (8120, -1508, -319)), 3, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0369 : BasePool := (.node gPool6p67_pool67Part0367
    gPool6p67_pool67Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0370 : BasePool := (.node gPool6p67_pool67Part0366
    gPool6p67_pool67Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0371 : BasePool := (.leaf ⟨((7735, -1552, 2464), (2320,
    7511,
    -2552), (-1760, 3080, 7465)), 3, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0372 : BasePool := (.leaf ⟨((1985, 7972, -904), (3620,
    -1721,
    -7228), (-7160, 1340, -3905)), 3, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0373 : BasePool := (.node gPool6p67_pool67Part0371
    gPool6p67_pool67Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0374 : BasePool := (.leaf ⟨((-7265, -1312, -3716), (80,
    -7841, 2612), (-3940, 2260, 6905)), 3, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0375 : BasePool := (.leaf ⟨((-5335, -5960, -2080), (4280,
    -5417, 4544), (-4640, 1856, 6583)), 3, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0376 : BasePool := (.node gPool6p67_pool67Part0374
    gPool6p67_pool67Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0377 : BasePool := (.node gPool6p67_pool67Part0373
    gPool6p67_pool67Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0378 : BasePool := (.node gPool6p67_pool67Part0370
    gPool6p67_pool67Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0379 : BasePool := (.node gPool6p67_pool67Part0363
    gPool6p67_pool67Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0380 : BasePool := (.node gPool6p67_pool67Part0348
    gPool6p67_pool67Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0381 : BasePool := (.node gPool6p67_pool67Part0317
    gPool6p67_pool67Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0382 : BasePool := (.leaf ⟨((6815, 580, 4640), (-2780,
    7097,
    3196), (-3760, -4196, 6047)), 3, 5, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0383 : BasePool := (.leaf ⟨((2015, -500, 8000), (6100,
    5447,
    -1196), (-5200, 6196, 1697)), 3, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0384 : BasePool := (.node gPool6p67_pool67Part0382
    gPool6p67_pool67Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0385 : BasePool := (.leaf ⟨((-2015, -5200, 6100), (8000,
    -1697, 1196), (500, 6196, 5447)), 3, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0386 : BasePool := (.leaf ⟨((-3335, 4988, -5684), (-7420,
    -959, 3512), (1460, 6520, 4865)), 3, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0387 : BasePool := (.node gPool6p67_pool67Part0385
    gPool6p67_pool67Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0388 : BasePool := (.node gPool6p67_pool67Part0384
    gPool6p67_pool67Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0389 : BasePool := (.leaf ⟨((1015, -5800, 5800), (-6440,
    -4183, -3056), (5080, -4144, -5033)), 3, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0390 : BasePool := (.leaf ⟨((7775, -1568, 2324), (2800,
    4001, -6668), (140, 7060, 4295)), 3, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0391 : BasePool := (.node gPool6p67_pool67Part0389
    gPool6p67_pool67Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0392 : BasePool := (.leaf ⟨((-7265, 3200, -2300), (80,
    -4703, -6796), (-3940, -5996, 4103)), 3, 6, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0393 : BasePool := (.leaf ⟨((6265, -5260, 1180), (3500,
    2593, -7024), (4100, 5824, 4193)), 3, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0394 : BasePool := (.node gPool6p67_pool67Part0392
    gPool6p67_pool67Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0395 : BasePool := (.node gPool6p67_pool67Part0391
    gPool6p67_pool67Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0396 : BasePool := (.node gPool6p67_pool67Part0388
    gPool6p67_pool67Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0397 : BasePool := (.leaf ⟨((-959, 4988, -6520), (-7420,
    -3335, -1460), (-3512, 5684,
    4865)), 4, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0398 : BasePool := (.leaf ⟨((-5767, 5044, 3100), (-844,
    3583, -7400), (-5860, -5480,
    -1985)), 4, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0399 : BasePool := (.node gPool6p67_pool67Part0397
    gPool6p67_pool67Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0400 : BasePool := (.leaf ⟨((-6401, 5132, -1000), (1420,
    185, -8140), (-5032,
    -6476, -1025)), 4, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0401 : BasePool := (.leaf ⟨((-3361, -6548, 3760), (3380,
    -4985, -5660), (6752,
    -764, 4705)), 4, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0402 : BasePool := (.node gPool6p67_pool67Part0400
    gPool6p67_pool67Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0403 : BasePool := (.node gPool6p67_pool67Part0399
    gPool6p67_pool67Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0404 : BasePool := (.leaf ⟨((-97, -4196, 7120), (7804,
    2297,
    1460),
    (-2720, 6740, 3935)), 4, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0405 : BasePool := (.leaf ⟨((-6535, 4060, -3020), (4196,
    7105, 472), (2828,
    -1160, -7679)), 4, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0406 : BasePool := (.node gPool6p67_pool67Part0404
    gPool6p67_pool67Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0407 : BasePool := (.leaf ⟨((1601, 1960, -7868), (-5432,
    -5695, -2524),
    (-6020, 5660, 185)), 4, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0408 : BasePool := (.leaf ⟨((-4255, 4540, 5440), (-932,
    -6649, 4820), (7024,
    1868, 3935)), 4, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0409 : BasePool := (.node gPool6p67_pool67Part0407
    gPool6p67_pool67Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0410 : BasePool := (.node gPool6p67_pool67Part0406
    gPool6p67_pool67Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0411 : BasePool := (.node gPool6p67_pool67Part0403
    gPool6p67_pool67Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0412 : BasePool := (.node gPool6p67_pool67Part0396
    gPool6p67_pool67Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0413 : BasePool := (.leaf ⟨((575, 7900, -2360),
    (-4252, 2311, 6700), (7064, 748, 4225)), 4, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0414 : BasePool := (.leaf ⟨((2015, 6100, 5200), (7540,
    377,
    -3364), (-2720, 5564, -5473)), 4, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0415 : BasePool := (.node gPool6p67_pool67Part0413
    gPool6p67_pool67Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0416 : BasePool := (.leaf ⟨((2815, -5260, 5720), (7540,
    377,
    -3364), (1880, 6364, 4927)), 4, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0417 : BasePool := (.leaf ⟨((-1535, 2408, -7756), (-8120,
    -319, 1508),
    (140, 7900, 2425)), 4, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0418 : BasePool := (.node gPool6p67_pool67Part0416
    gPool6p67_pool67Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0419 : BasePool := (.node gPool6p67_pool67Part0415
    gPool6p67_pool67Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0420 : BasePool := (.leaf ⟨((-5335, 3520, -5240), (-640,
    -7127,
    -4136), (-6280, -2264, 4873)), 4, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0421 : BasePool := (.leaf ⟨((-1375, 8128, -596), (-400,
    -671,
    -8228), (-8140, -1340, 505)), 4, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0422 : BasePool := (.node gPool6p67_pool67Part0420
    gPool6p67_pool67Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0423 : BasePool := (.leaf ⟨((-3455, -7468, 776), (2260,
    -1849, -7732), (7160, -3020, 2815)), 4, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0424 : BasePool := (.leaf ⟨((-2425, 724, -7868), (-140,
    8225,
    800), (7900, 368, -2401)), 4, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0425 : BasePool := (.node gPool6p67_pool67Part0423
    gPool6p67_pool67Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0426 : BasePool := (.node gPool6p67_pool67Part0422
    gPool6p67_pool67Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0427 : BasePool := (.node gPool6p67_pool67Part0419
    gPool6p67_pool67Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0428 : BasePool := (.leaf ⟨((1865, -7952,
    1264), (7280, 1111, -3752), (3440, 1960, 7255)), 4, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0429 : BasePool := (.leaf ⟨((1705, -496, 8072),
    (-3760, 7255, 1240), (-7160, -3928, 1271)), 4, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0430 : BasePool := (.node gPool6p67_pool67Part0428
    gPool6p67_pool67Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0431 : BasePool := (.leaf ⟨((-7735, 16, -2912),
    (-1040, -7735, 2720), (-2720, 2912, 7241)), 4, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0432 : BasePool := (.leaf ⟨((-8135, 1460, 20), (-1420,
    -7937, 1816), (340, 1784, 8063)), 4, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0433 : BasePool := (.node gPool6p67_pool67Part0431
    gPool6p67_pool67Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0434 : BasePool := (.node gPool6p67_pool67Part0430
    gPool6p67_pool67Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0435 : BasePool := (.leaf ⟨((-2345, -5632, 5576),
    (-7040, 4151, 1232), (-3640, -4400, -5975)), 4, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0436 : BasePool := (.leaf ⟨((7415, -3416, 1288),
    (-1960, -6185, -5120), (3080, 4288, -6359)), 4, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0437 : BasePool := (.node gPool6p67_pool67Part0435
    gPool6p67_pool67Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0438 : BasePool := (.leaf ⟨((-4025, 7196,
    572), (-3140, -2335, 7280), (6500, 3328, 3871)), 4, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0439 : BasePool := (.leaf ⟨((-5085, -5970,
    -2610), (-270, 3501, -7482), (6510, -4518, -2349)), 0, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0440 : BasePool := (.node gPool6p67_pool67Part0438
    gPool6p67_pool67Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0441 : BasePool := (.node gPool6p67_pool67Part0437
    gPool6p67_pool67Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0442 : BasePool := (.node gPool6p67_pool67Part0434
    gPool6p67_pool67Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0443 : BasePool := (.node gPool6p67_pool67Part0427
    gPool6p67_pool67Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0444 : BasePool := (.node gPool6p67_pool67Part0412
    gPool6p67_pool67Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0445 : BasePool := (.leaf ⟨((2825, -7400, -2360), (1400,
    -1985, 7900), (-7640, -3100, 575)), 4, 0,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0446 : BasePool := (.leaf ⟨((-5565, -6030, 990), (6066,
    -5613, -90), (738, 666, 8205)), 0, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0447 : BasePool := (.node gPool6p67_pool67Part0445
    gPool6p67_pool67Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0448 : BasePool := (.leaf ⟨((-553, 7640, 3104), (-5080,
    2135, -6160), (-6496, -2320, 4553)), 1, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0449 : BasePool := (.leaf ⟨((1663, -3284, -7400), (-8084,
    -263, -1700), (440, 7580, -3265)), 1, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0450 : BasePool := (.node gPool6p67_pool67Part0448
    gPool6p67_pool67Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0451 : BasePool := (.node gPool6p67_pool67Part0447
    gPool6p67_pool67Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0452 : BasePool := (.leaf ⟨((-2345, -5576, 5632), (3640,
    -5975, -4400), (7040, 1232, 4151)), 1, 5,
    4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0453 : BasePool := (.leaf ⟨((1015, 7192, -3944), (-6680,
    3031, 3808), (4760, 2720, 6185)), 1, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0454 : BasePool := (.node gPool6p67_pool67Part0452
    gPool6p67_pool67Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0455 : BasePool := (.leaf ⟨((-6815, 4672, 196), (-2320,
    -3679, 7028), (4060, 5740, 4345)), 1, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0456 : BasePool := (.leaf ⟨((-7265, 3940, -80), (-2300,
    -4103, 6796), (3200, 5996, 4703)), 1, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0457 : BasePool := (.node gPool6p67_pool67Part0455
    gPool6p67_pool67Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0458 : BasePool := (.node gPool6p67_pool67Part0454
    gPool6p67_pool67Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0459 : BasePool := (.node gPool6p67_pool67Part0451
    gPool6p67_pool67Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0460 : BasePool := (.leaf ⟨((-1535, 4984, 6412), (4760,
    -4735, 4820), (6580, 4588, -1991)), 1, 5,
    15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0461 : BasePool := (.leaf ⟨((-3455, 4372, -6104), (3860,
    -4729, -5572), (-6440, -5180, -65)), 1, 5, 20,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0462 : BasePool := (.node gPool6p67_pool67Part0460
    gPool6p67_pool67Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0463 : BasePool := (.leaf ⟨((3385, -7244, 2092), (-6740,
    -3935, -2720), (3380, -592, -7519)), 1, 6,
    15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0464 : BasePool := (.leaf ⟨((3463, -5684, -4900), (-5684,
    1537, -5800), (4900, 5800, -3265)), 2, 4, 13,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0465 : BasePool := (.node gPool6p67_pool67Part0463
    gPool6p67_pool67Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0466 : BasePool := (.node gPool6p67_pool67Part0462
    gPool6p67_pool67Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0467 : BasePool := (.leaf ⟨((4319, 308, -7040), (-6380,
    -3335, -4060), (-2992, 7556, -1505)),
    2, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0468 : BasePool := (.leaf ⟨((4025, -3316, 6412), (-3860,
    5215, 5120), (-6100, -5488, 991)), 2, 5,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0469 : BasePool := (.node gPool6p67_pool67Part0467
    gPool6p67_pool67Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0470 : BasePool := (.leaf ⟨((2593, -7540, 2176), (4780,
    3335, 5860), (-6224, -580, 5407)), 3, 3,
    4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0471 : BasePool := (.leaf ⟨((-4225, 3640, -6100), (-3944,
    -7105, -1508), (-5908, 2140, 5369)), 3, 3, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0472 : BasePool := (.node gPool6p67_pool67Part0470
    gPool6p67_pool67Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0473 : BasePool := (.node gPool6p67_pool67Part0469
    gPool6p67_pool67Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0474 : BasePool := (.node gPool6p67_pool67Part0466
    gPool6p67_pool67Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0475 : BasePool := (.node gPool6p67_pool67Part0459
    gPool6p67_pool67Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0476 : BasePool := (.leaf ⟨((-1535, 4760, 6580), (-4984,
    4735, -4588),
    (-6412, -4820, 1991)), 3, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0477 : BasePool := (.leaf ⟨((-3455, -4840, 5740), (-56,
    6335, 5308),
    (-7508, 2180, -2681)), 3, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0478 : BasePool := (.node gPool6p67_pool67Part0476
    gPool6p67_pool67Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0479 : BasePool := (.leaf ⟨((1663, 3416, -7340), (4984,
    -6337,
    -1820), (-6380, -4060, -3335)), 3, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0480 : BasePool := (.leaf ⟨((4553, 6160, -3104), (2320,
    2135,
    7640), (6496, -5080, -553)), 4, 3, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0481 : BasePool := (.node gPool6p67_pool67Part0479
    gPool6p67_pool67Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0482 : BasePool := (.node gPool6p67_pool67Part0478
    gPool6p67_pool67Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0483 : BasePool := (.leaf ⟨((-5887, -4760, 3316),
    (5800, -4735, 3500), (-116, 4820, 6713)), 4, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0484 : BasePool := (.leaf ⟨((-1663, -6380, 4984),
    (-7340, 3335, 1820), (-3416, -4060, -6337)), 4, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0485 : BasePool := (.node gPool6p67_pool67Part0483
    gPool6p67_pool67Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0486 : BasePool := (.leaf ⟨((-2687, -6184,
    -4780), (-7816, 2113, 1660), (-20, 5060, -6535)), 4, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0487 : BasePool := (.leaf ⟨((-8033, 944, 1700),
    (-1856, -1567, -7900), (-580, -8060, 1735)), 4, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0488 : BasePool := (.node gPool6p67_pool67Part0486
    gPool6p67_pool67Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0489 : BasePool := (.node gPool6p67_pool67Part0485
    gPool6p67_pool67Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0490 : BasePool := (.node gPool6p67_pool67Part0482
    gPool6p67_pool67Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0491 : BasePool := (.leaf ⟨((-4703, -6796, 80), (5996,
    -4103, 3940), (-3200, 2300, 7265)), 4, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0492 : BasePool := (.leaf ⟨((-3935, 3104, 6572), (3760,
    7265, -1180), (-6220, 2428, -4871)), 4, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0493 : BasePool := (.node gPool6p67_pool67Part0491
    gPool6p67_pool67Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0494 : BasePool := (.leaf ⟨((5945, -5684, -812), (5740,
    5855, 1040), (-140, -1312, 8159)), 4, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0495 : BasePool := (.leaf ⟨((-6185, -5464, -448), (3160,
    -4105, 6440), (-4480, 4648, 5161)), 4, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0496 : BasePool := (.node gPool6p67_pool67Part0494
    gPool6p67_pool67Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0497 : BasePool := (.node gPool6p67_pool67Part0493
    gPool6p67_pool67Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0498 : BasePool := (.leaf ⟨((-6815, 4388, 1616), (580,
    -2041, 7988), (4640, 6700, 1375)), 4, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0499 : BasePool := (.leaf ⟨((7255, -3248, -2264), (3440,
    7511, 248), (1960, -1160, 7945)), 1, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0500 : BasePool := (.node gPool6p67_pool67Part0498
    gPool6p67_pool67Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0501 : BasePool := (.leaf ⟨((4735, -4760, -4820), (5800,
    5887, -116), (3500, -3316, 6713)), 1, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0502 : BasePool := (.leaf ⟨((8135, -1124, -932), (860,
    -575,
    8200), (-1180, -8168, -449)), 4, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0503 : BasePool := (.node gPool6p67_pool67Part0501
    gPool6p67_pool67Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0504 : BasePool := (.node gPool6p67_pool67Part0500
    gPool6p67_pool67Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0505 : BasePool := (.node gPool6p67_pool67Part0497
    gPool6p67_pool67Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0506 : BasePool := (.node gPool6p67_pool67Part0490
    gPool6p67_pool67Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0507 : BasePool := (.node gPool6p67_pool67Part0475
    gPool6p67_pool67Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0508 : BasePool := (.node gPool6p67_pool67Part0444
    gPool6p67_pool67Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0509 : BasePool := (.node gPool6p67_pool67Part0381
    gPool6p67_pool67Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p67_pool67Part0510 : BasePool := (.node gPool6p67_pool67Part0254
    gPool6p67_pool67Part0509)

/-- Generated certificate root. -/
noncomputable def pool67 : BasePool := gPool6p67_pool67Part0510

theorem pool67_ok : poolValid 19 29 dirs19 dirs29 pool67 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
