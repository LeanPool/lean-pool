/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p27 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool27` for the quad geo pool2p27 case. -/
noncomputable abbrev gPool2p27_pool27Part0000 : BasePool := (.leaf ⟨((535, -5840, 80), (5584, 535,
    1712), (-1712, -80, 5609)), 2, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0001 : BasePool := (.leaf ⟨((-1057, 5420, -1976), (-4180,
    665, 4060),
    (3976, 2140, 3743)), 2, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0002 : BasePool := (.node gPool2p27_pool27Part0000
    gPool2p27_pool27Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0003 : BasePool := (.leaf ⟨((439, 5800, 752), (5848,
    -425,
    -136),
    (-80, 760, -5815)), 2, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0004 : BasePool := (.leaf ⟨((-2975, -3740, -3400), (3556,
    1255, -4492), (3592,
    -4340, 1631)), 2, 2, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0005 : BasePool := (.node gPool2p27_pool27Part0003
    gPool2p27_pool27Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0006 : BasePool := (.node gPool2p27_pool27Part0002
    gPool2p27_pool27Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0007 : BasePool := (.leaf ⟨((1537, 3580, -4384), (5660,
    -985,
    1180), (-16, -4540, -3713)), 2, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0008 : BasePool := (.leaf ⟨((2791, 4900, -1612), (-2788,
    2975, 4216),
    (4340, -1240, 3745)), 2, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0009 : BasePool := (.node gPool2p27_pool27Part0007
    gPool2p27_pool27Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0010 : BasePool := (.leaf ⟨((-4631, -2000, -2992), (2608,
    -5225,
    -544), (-2480, -1760, 5015)), 2, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0011 : BasePool := (.leaf ⟨((-2615, -5240, 320), (136,
    -425,
    -5848),
    (5248, -2600, 311)), 2, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0012 : BasePool := (.node gPool2p27_pool27Part0010
    gPool2p27_pool27Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0013 : BasePool := (.node gPool2p27_pool27Part0009
    gPool2p27_pool27Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0014 : BasePool := (.node gPool2p27_pool27Part0006
    gPool2p27_pool27Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0015 : BasePool := (.leaf ⟨((1855, 4660, -3040),
    (-916, -2905, -5012), (-5488, 2060, -191)), 2, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0016 : BasePool := (.leaf ⟨((4777, 3400, -136), (1720,
    -2615, -4960), (-2936, 4000, -3127)), 2, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0017 : BasePool := (.node gPool2p27_pool27Part0015
    gPool2p27_pool27Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0018 : BasePool := (.leaf ⟨((5089, 2680, 1148),
    (2648, -5215, 436), (1220, 140, -5735)), 2, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0019 : BasePool := (.leaf ⟨((799, -5180, -2632), (-3332,
    -2585, 4076), (-4760, 940, -3295)), 2, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0020 : BasePool := (.node gPool2p27_pool27Part0018
    gPool2p27_pool27Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0021 : BasePool := (.node gPool2p27_pool27Part0017
    gPool2p27_pool27Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0022 : BasePool := (.leaf ⟨((-1207, 4280,
    -3824), (-3400, 2615, 4000), (4624, 3040, 1943)), 2, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0023 : BasePool := (.leaf ⟨((4097, 3440, 2404),
    (2720, -4735, 2140), (3196, -380, -4903)), 2, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0024 : BasePool := (.node gPool2p27_pool27Part0022
    gPool2p27_pool27Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0025 : BasePool := (.leaf ⟨((-3295, -940,
    -4760), (-3668, 4249, 1700), (3176, 3932, -2975)), 2, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0026 : BasePool := (.leaf ⟨((-1207, -4624, 3400),
    (3824, 1943, 4000), (-4280, 3040, 2615)), 2, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0027 : BasePool := (.node gPool2p27_pool27Part0025
    gPool2p27_pool27Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0028 : BasePool := (.node gPool2p27_pool27Part0024
    gPool2p27_pool27Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0029 : BasePool := (.node gPool2p27_pool27Part0021
    gPool2p27_pool27Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0030 : BasePool := (.node gPool2p27_pool27Part0014
    gPool2p27_pool27Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0031 : BasePool := (.leaf ⟨((1559, -4912, 2800), (-1360,
    -3145, -4760), (5488, 616, -1975)), 2, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0032 : BasePool := (.leaf ⟨((-5857, -124, 280), (124,
    3943,
    4340), (-280, 4340, -3935)), 2, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0033 : BasePool := (.node gPool2p27_pool27Part0031
    gPool2p27_pool27Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0034 : BasePool := (.leaf ⟨((2377, 3064, 4400), (136,
    4777,
    -3400), (-5360, 1480, 1865)), 2, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0035 : BasePool := (.leaf ⟨((-95,
    4660, 3560), (-5492, -1319, 1580), (2056, -3308, 4385)), 2, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0036 : BasePool := (.node gPool2p27_pool27Part0034
    gPool2p27_pool27Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0037 : BasePool := (.node gPool2p27_pool27Part0033
    gPool2p27_pool27Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0038 : BasePool := (.leaf ⟨((1375, -5000, -2740), (-2888,
    -3041, 4100), (-4916, 388, -3175)), 2, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0039 : BasePool := (.leaf ⟨((-359, 2212, 5420), (-700,
    5375,
    -2240), (-5812, -784, -65)), 2, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0040 : BasePool := (.node gPool2p27_pool27Part0038
    gPool2p27_pool27Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0041 : BasePool := (.leaf ⟨((-5735, -620, -1060), (-1228,
    2879, 4960), (-4, 5072, -2945)), 2, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0042 : BasePool := (.leaf ⟨((-865, -3400, -4700), (-3400,
    -3553, 3196), (-4700, 3196, -1447)), 2, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0043 : BasePool := (.node gPool2p27_pool27Part0041
    gPool2p27_pool27Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0044 : BasePool := (.node gPool2p27_pool27Part0040
    gPool2p27_pool27Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0045 : BasePool := (.node gPool2p27_pool27Part0037
    gPool2p27_pool27Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0046 : BasePool := (.leaf ⟨((5215, 1720, 2060), (1240,
    -5537, 1484), (2380, -884, -5287)), 2, 5, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0047 : BasePool := (.leaf ⟨((-5735, -740, 980), (1220,
    -3967, 4144), (140, 4256, 4033)), 2, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0048 : BasePool := (.node gPool2p27_pool27Part0046
    gPool2p27_pool27Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0049 : BasePool := (.leaf ⟨((-3815, -308, -4444), (-2420,
    -4769, 2408), (-3740, 3400, 2975)), 2, 5, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0050 : BasePool := (.leaf ⟨((-2585, -3860, -3580), (5260,
    -1727, -1936), (220, -4064, 4223)), 2, 5, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0051 : BasePool := (.node gPool2p27_pool27Part0049
    gPool2p27_pool27Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0052 : BasePool := (.node gPool2p27_pool27Part0048
    gPool2p27_pool27Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0053 : BasePool := (.leaf ⟨((-65, -5120, -2860), (5680,
    -767, 1244), (-1460, -2756, 4967)),
    2, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0054 : BasePool := (.leaf ⟨((2465, -5236, 952), (-4340,
    -2585, -2980), (3080, 548, -4961)), 2, 5,
    15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0055 : BasePool := (.node gPool2p27_pool27Part0053
    gPool2p27_pool27Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0056 : BasePool := (.leaf ⟨((5015, 2480, -1760), (1360,
    1207, 5576), (2720, -5176, 457)), 2, 5,
    17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0057 : BasePool := (.leaf ⟨((-935, 5092, 2756), (-4420,
    -2431, 2992), (3740, -1600, 4225)), 2, 5, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0058 : BasePool := (.node gPool2p27_pool27Part0056
    gPool2p27_pool27Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0059 : BasePool := (.node gPool2p27_pool27Part0055
    gPool2p27_pool27Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0060 : BasePool := (.node gPool2p27_pool27Part0052
    gPool2p27_pool27Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0061 : BasePool := (.node gPool2p27_pool27Part0045
    gPool2p27_pool27Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0062 : BasePool := (.node gPool2p27_pool27Part0030
    gPool2p27_pool27Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0063 : BasePool := (.leaf ⟨((-5735, -140, 1220), (980,
    -4033, 4144),
    (740, 4256, 3967)), 2, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0064 : BasePool := (.leaf ⟨((1895, 164, 5548), (5540,
    -415,
    -1880), (340, 5848,
    -289)), 2, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0065 : BasePool := (.node gPool2p27_pool27Part0063
    gPool2p27_pool27Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0066 : BasePool := (.leaf ⟨((2945, 5072, 4), (-4960,
    2879,
    1228), (1060, -620,
    5735)), 2, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0067 : BasePool := (.leaf ⟨((1055, 1988, 5416), (-1540,
    -5209, 2212), (5560, -1820, -415)),
    2, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0068 : BasePool := (.node gPool2p27_pool27Part0066
    gPool2p27_pool27Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0069 : BasePool := (.node gPool2p27_pool27Part0065
    gPool2p27_pool27Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0070 : BasePool := (.leaf ⟨((-4865, -3200, -700), (2480,
    -4417, 2956), (-2140,
    2156, 5017)), 2, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0071 : BasePool := (.leaf ⟨((1895, -5540, -340), (-5372,
    -1921, 1360), (-1396, -128,
    -5695)), 3, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0072 : BasePool := (.node gPool2p27_pool27Part0070
    gPool2p27_pool27Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0073 : BasePool := (.leaf ⟨((5159, 2212, 1700), (-100,
    -3425, 4760), (2788, -4216,
    -2975)), 3, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0074 : BasePool := (.leaf ⟨((-4183, -3944, 1160), (-3944,
    3383, -2720), (1160, -2720,
    -5065)), 3, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0075 : BasePool := (.node gPool2p27_pool27Part0073
    gPool2p27_pool27Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0076 : BasePool := (.node gPool2p27_pool27Part0072
    gPool2p27_pool27Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0077 : BasePool := (.node gPool2p27_pool27Part0069
    gPool2p27_pool27Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0078 : BasePool := (.leaf ⟨((439, -5848, -80), (-5800,
    -425,
    -760), (752, 136, -5815)), 3, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0079 : BasePool := (.leaf ⟨((3425, 100, 4760), (-3428,
    4121,
    2380),
    (-3304, -4172, 2465)), 3, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0080 : BasePool := (.node gPool2p27_pool27Part0078
    gPool2p27_pool27Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0081 : BasePool := (.leaf ⟨((4279, 3272, 2320), (-1480,
    -1865,
    5360), (3728, -4496, -535)), 3, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0082 : BasePool := (.leaf ⟨((3041, -3512, -3580), (-520,
    -4385, 3860),
    (-4988, -1684, -2585)), 3, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0083 : BasePool := (.node gPool2p27_pool27Part0081
    gPool2p27_pool27Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0084 : BasePool := (.node gPool2p27_pool27Part0080
    gPool2p27_pool27Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0085 : BasePool := (.leaf ⟨((-599, -5560, 1768), (-632,
    -1705, -5576), (5800, -760, -425)), 3, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0086 : BasePool := (.leaf ⟨((-1057, 4180, -3976), (-5420,
    665,
    2140), (1976, 4060, 3743)), 3, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0087 : BasePool := (.node gPool2p27_pool27Part0085
    gPool2p27_pool27Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0088 : BasePool := (.leaf ⟨((-2465, 4760, 2380), (-1624,
    1825,
    -5332), (-5068, -2900, 551)), 3, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0089 : BasePool := (.leaf ⟨((-1481, -1720, -5408),
    (-4792,
    -2615,
    2144), (-3040, 4960, -745)), 3, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0090 : BasePool := (.node gPool2p27_pool27Part0088
    gPool2p27_pool27Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0091 : BasePool := (.node gPool2p27_pool27Part0087
    gPool2p27_pool27Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0092 : BasePool := (.node gPool2p27_pool27Part0084
    gPool2p27_pool27Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0093 : BasePool := (.node gPool2p27_pool27Part0077
    gPool2p27_pool27Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0094 : BasePool := (.leaf ⟨((4735,
    1760, 2980), (3344, -1025, -4708), (-892, 5500, -1831)), 3, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0095 : BasePool := (.leaf ⟨((3241, -40,
    4888), (-1112, 5705, 784), (-4760, -1360, 3145)), 3, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0096 : BasePool := (.node gPool2p27_pool27Part0094
    gPool2p27_pool27Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0097 : BasePool := (.leaf ⟨((-1865, 5360,
    1480), (4496, 535, 3728), (3272, 2320, -4279)), 3, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0098 : BasePool := (.leaf ⟨((-1249, 3460, 4568),
    (3068, -3545, 3524), (4840, 3140, -1055)), 3, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0099 : BasePool := (.node gPool2p27_pool27Part0097
    gPool2p27_pool27Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0100 : BasePool := (.node gPool2p27_pool27Part0096
    gPool2p27_pool27Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0101 : BasePool := (.leaf ⟨((-4681,
    -1880, -2992), (-808, -4265, 3944), (-3440, 3560, 3145)), 3, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0102 : BasePool := (.leaf ⟨((641, -5120,
    -2788), (4912, 1985, -2516), (3140, -2060, 4505)), 3, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0103 : BasePool := (.node gPool2p27_pool27Part0101
    gPool2p27_pool27Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0104 : BasePool := (.leaf ⟨((2023, 1700,
    5236), (-3260, 4865, -320), (-4436, -2800, 2623)), 3, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0105 : BasePool := (.leaf ⟨((-4375, -2240, 3200),
    (-1216, -3785, -4312), (3712, -3880, 2359)), 3, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0106 : BasePool := (.node gPool2p27_pool27Part0104
    gPool2p27_pool27Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0107 : BasePool := (.node gPool2p27_pool27Part0103
    gPool2p27_pool27Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0108 : BasePool := (.node gPool2p27_pool27Part0100
    gPool2p27_pool27Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0109 : BasePool := (.leaf ⟨((95, 3160, 4940), (5864, -95,
    -52), (52, 4940, -3161)), 3, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0110 : BasePool := (.leaf ⟨((4121, -3428,
    -2380), (100, 3425, -4760), (4172, 3304, 2465)), 3, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0111 : BasePool := (.node gPool2p27_pool27Part0109
    gPool2p27_pool27Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0112 : BasePool := (.leaf ⟨((4639, 1148,
    3400), (-3460, 2905, 3740), (-952, -4964, 2975)), 3, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0113 : BasePool := (.leaf ⟨((-4441, -3812, 380),
    (3260, -3455, 3440), (-2012, 2816, 4735)), 3, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0114 : BasePool := (.node gPool2p27_pool27Part0112
    gPool2p27_pool27Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0115 : BasePool := (.node gPool2p27_pool27Part0111
    gPool2p27_pool27Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0116 : BasePool := (.leaf ⟨((-2665,
    4624, 2432), (-1040, -3145, 4840), (5120, 1768, 2249)), 3, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0117 : BasePool := (.leaf ⟨((-4135, 4132,
    476), (1820, 2401, -5032), (-3740, -3400, -2975)), 3, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0118 : BasePool := (.node gPool2p27_pool27Part0116
    gPool2p27_pool27Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0119 : BasePool := (.leaf ⟨((2975, 2788,
    -4216), (-4900, 2791, -1612), (1240, 4340, 3745)), 3, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0120 : BasePool := (.leaf ⟨((2135, 2680, 4760),
    (5000, -3017, -544), (2200, 4256, -3383)), 3, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0121 : BasePool := (.node gPool2p27_pool27Part0119
    gPool2p27_pool27Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0122 : BasePool := (.node gPool2p27_pool27Part0118
    gPool2p27_pool27Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0123 : BasePool := (.node gPool2p27_pool27Part0115
    gPool2p27_pool27Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0124 : BasePool := (.node gPool2p27_pool27Part0108
    gPool2p27_pool27Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0125 : BasePool := (.node gPool2p27_pool27Part0093
    gPool2p27_pool27Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0126 : BasePool := (.node gPool2p27_pool27Part0062
    gPool2p27_pool27Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0127 : BasePool := (.leaf ⟨((-2615, -4000, 3400), (-4960,
    3127, -136), (-1720, -2936, -4777)), 3,
    6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0128 : BasePool := (.leaf ⟨((5215, 2060, 1720), (2380,
    -5287, -884), (1240, 1484, -5537)), 3, 6, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0129 : BasePool := (.node gPool2p27_pool27Part0127
    gPool2p27_pool27Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0130 : BasePool := (.leaf ⟨((4135, 4100, 700), (-700,
    -287,
    5816), (4100, -4184, 287)), 3, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0131 : BasePool := (.leaf ⟨((665, -5420, -2140), (4180,
    -1057, 3976), (-4060, -1976, 3743)), 3, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0132 : BasePool := (.node gPool2p27_pool27Part0130
    gPool2p27_pool27Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0133 : BasePool := (.node gPool2p27_pool27Part0129
    gPool2p27_pool27Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0134 : BasePool := (.leaf ⟨((-385, -2000, -5500), (5600,
    -1727, 236), (-1700, -5236, 2023)), 3, 6,
    12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0135 : BasePool := (.leaf ⟨((4895, 2056, 2492), (-2840,
    4895, 1540), (-1540, -2492, 5081)), 3, 6, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0136 : BasePool := (.node gPool2p27_pool27Part0134
    gPool2p27_pool27Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0137 : BasePool := (.leaf ⟨((-935, 2756, 5092), (3740,
    4225,
    -1600), (-4420, 2992, -2431)), 3, 6,
    17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0138 : BasePool := (.leaf ⟨((-2945, -4060, -3040), (3332,
    -4199, 2380), (-3824, -532, 4415)), 4, 1, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0139 : BasePool := (.node gPool2p27_pool27Part0137
    gPool2p27_pool27Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0140 : BasePool := (.node gPool2p27_pool27Part0136
    gPool2p27_pool27Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0141 : BasePool := (.node gPool2p27_pool27Part0133
    gPool2p27_pool27Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0142 : BasePool := (.leaf ⟨((-5471, -1228, -1720), (1460,
    1255, -5540), (1528,
    -5596, -865)), 4, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0143 : BasePool := (.leaf ⟨((3239, 3052, 3820), (4340,
    -3905, -560), (2252, 3136,
    -4415)), 4, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0144 : BasePool := (.node gPool2p27_pool27Part0142
    gPool2p27_pool27Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0145 : BasePool := (.leaf ⟨((-5015, 80, -3040), (2992,
    -919,
    -4960), (-544,
    -5792, 745)), 4, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0146 : BasePool := (.leaf ⟨((-1921, 4672, 2980), (1360,
    3455, -4540), (-5372, -796,
    -2215)), 4, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0147 : BasePool := (.node gPool2p27_pool27Part0145
    gPool2p27_pool27Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0148 : BasePool := (.node gPool2p27_pool27Part0144
    gPool2p27_pool27Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0149 : BasePool := (.leaf ⟨((-479, 5780, 872), (4372,
    935,
    -3796),
    (-3880, 340, -4385)), 4, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0150 : BasePool := (.leaf ⟨((-289, -5780, 952), (-3052,
    -665, -4964), (5000,
    -740, -2975)), 4, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0151 : BasePool := (.node gPool2p27_pool27Part0149
    gPool2p27_pool27Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0152 : BasePool := (.leaf ⟨((-1447, -4700, 3196), (-4700,
    -865, -3400),
    (3196, -3400, -3553)), 4, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0153 : BasePool := (.leaf ⟨((-3545, -4660, -340), (436,
    95,
    -5848), (4652,
    -3560, 289)), 4, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0154 : BasePool := (.node gPool2p27_pool27Part0152
    gPool2p27_pool27Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0155 : BasePool := (.node gPool2p27_pool27Part0151
    gPool2p27_pool27Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0156 : BasePool := (.node gPool2p27_pool27Part0148
    gPool2p27_pool27Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0157 : BasePool := (.node gPool2p27_pool27Part0141
    gPool2p27_pool27Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0158 : BasePool := (.leaf ⟨((3007, 4940, -976),
    (-340, -935, -5780), (-5024, 3020, -193)), 4, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0159 : BasePool := (.leaf ⟨((-1055, -4840, 3140), (-2104,
    3295, 4372), (-5372, -340, -2329)), 4, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0160 : BasePool := (.node gPool2p27_pool27Part0158
    gPool2p27_pool27Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0161 : BasePool := (.leaf ⟨((4447, 2600, 2804), (-3560,
    4385, 1580), (-1396, -2900, 4903)), 4, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0162 : BasePool := (.leaf ⟨((4183, 1880, 3656), (-3560,
    4265,
    1880), (-2056, -3560, 4183)), 4, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0163 : BasePool := (.node gPool2p27_pool27Part0161
    gPool2p27_pool27Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0164 : BasePool := (.node gPool2p27_pool27Part0160
    gPool2p27_pool27Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0165 : BasePool := (.leaf ⟨((-1601, 5420, 1568),
    (-5068, -665, -2876), (-2480, -2140, 4865)), 4, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0166 : BasePool := (.leaf ⟨((-1601, 4400, -3532),
    (5632, 1025, -1276), (-340, -3740, -4505)), 4, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0167 : BasePool := (.node gPool2p27_pool27Part0165
    gPool2p27_pool27Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0168 : BasePool := (.leaf ⟨((4681, 3440, -808),
    (2992, -3145, 3944), (1880, -3560, -4265)), 4, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0169 : BasePool := (.leaf ⟨((-2023, -3260, -4436),
    (-1700, 4865, -2800), (5236, 320, -2623)), 4, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0170 : BasePool := (.node gPool2p27_pool27Part0168
    gPool2p27_pool27Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0171 : BasePool := (.node gPool2p27_pool27Part0167
    gPool2p27_pool27Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0172 : BasePool := (.node gPool2p27_pool27Part0164
    gPool2p27_pool27Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0173 : BasePool := (.leaf ⟨((425, -5240, -2600), (-136,
    -2615, 5248), (-5848, -320, -311)), 4, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0174 : BasePool := (.leaf ⟨((-4063, -3560, 2284), (-3400,
    865, -4700), (2516, -4580, -2663)), 4, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0175 : BasePool := (.node gPool2p27_pool27Part0173
    gPool2p27_pool27Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0176 : BasePool := (.leaf ⟨((737, 3784, 4420), (-2216,
    -3937, 3740), (5380, -2140, 935)), 4, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0177 : BasePool := (.leaf ⟨((991, -88, 5780), (1480,
    -5665,
    -340), (5588, 1516, -935)), 4, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0178 : BasePool := (.node gPool2p27_pool27Part0176
    gPool2p27_pool27Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0179 : BasePool := (.node gPool2p27_pool27Part0175
    gPool2p27_pool27Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0180 : BasePool := (.leaf ⟨((457, -5176, 2720), (-5576,
    -1207, -1360), (1760, -2480, -5015)), 4, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0181 : BasePool := (.leaf ⟨((5569, 1808, -340), (-1600,
    4225, -3740), (-908, 3644, 4505)), 4, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0182 : BasePool := (.node gPool2p27_pool27Part0180
    gPool2p27_pool27Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0183 : BasePool := (.leaf ⟨((2945, 3040, 4060), (-2128,
    -3521, 4180), (4604, -3572, -665)), 4, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0184 : BasePool := (.leaf ⟨((2201, 5332, 1060), (2420,
    -1985, 4960), (4868, -1424, -2945)), 4, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0185 : BasePool := (.node gPool2p27_pool27Part0183
    gPool2p27_pool27Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0186 : BasePool := (.node gPool2p27_pool27Part0182
    gPool2p27_pool27Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0187 : BasePool := (.node gPool2p27_pool27Part0179
    gPool2p27_pool27Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0188 : BasePool := (.node gPool2p27_pool27Part0172
    gPool2p27_pool27Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0189 : BasePool := (.node gPool2p27_pool27Part0157
    gPool2p27_pool27Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0190 : BasePool := (.leaf ⟨((-3713, -16, -4540), (-4384,
    1537, 3580), (1180, 5660,
    -985)), 4, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0191 : BasePool := (.leaf ⟨((3047, -4196, 2740), (3196,
    4097, 2720), (-3860, 80, 4415)), 4,
    4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0192 : BasePool := (.node gPool2p27_pool27Part0190
    gPool2p27_pool27Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0193 : BasePool := (.leaf ⟨((1759, 5588, -280), (3820,
    -985,
    4340), (4088, -1484, -3935)), 4,
    4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0194 : BasePool := (.leaf ⟨((935, -5780, 340), (4372,
    479,
    -3880), (3796, 872, 4385)), 4, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0195 : BasePool := (.node gPool2p27_pool27Part0193
    gPool2p27_pool27Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0196 : BasePool := (.node gPool2p27_pool27Part0192
    gPool2p27_pool27Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0197 : BasePool := (.leaf ⟨((-2615, 5120, 1160), (4352,
    2839, -2720), (-2936, -352, -5065)), 4, 4,
    12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0198 : BasePool := (.leaf ⟨((1759, 4088, -3820), (280,
    3935,
    4340), (5588, -1484, 985)), 4, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0199 : BasePool := (.node gPool2p27_pool27Part0197
    gPool2p27_pool27Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0200 : BasePool := (.leaf ⟨((415, -5848, 164), (-1880,
    -289,
    -5548), (5540, 340, -1895)), 4, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0201 : BasePool := (.leaf ⟨((-3455, -544, -4708), (1360,
    -5695, -340), (-4540, -1292, 3481)), 4, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0202 : BasePool := (.node gPool2p27_pool27Part0200
    gPool2p27_pool27Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0203 : BasePool := (.node gPool2p27_pool27Part0199
    gPool2p27_pool27Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0204 : BasePool := (.node gPool2p27_pool27Part0196
    gPool2p27_pool27Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0205 : BasePool := (.leaf ⟨((-4225, -3644, -1808), (3740,
    -4505, 340), (-1600, -908, 5569)),
    4, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0206 : BasePool := (.leaf ⟨((-5065, 352, -2936), (2720,
    2839, -4352), (1160, -5120, -2615)), 4, 6,
    6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0207 : BasePool := (.node gPool2p27_pool27Part0205
    gPool2p27_pool27Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0208 : BasePool := (.leaf ⟨((2215, 1844, 5108), (-3860,
    4415, 80), (-3820, -3392, 2881)), 4, 6, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0209 : BasePool := (.leaf ⟨((-935, -5644, 1292), (4940,
    -95,
    3160), (-3020, 1592, 4769)), 4, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0210 : BasePool := (.node gPool2p27_pool27Part0208
    gPool2p27_pool27Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0211 : BasePool := (.node gPool2p27_pool27Part0207
    gPool2p27_pool27Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0212 : BasePool := (.leaf ⟨((-3427, -1886, 4370), (-3910,
    -1955, -3910), (2714, -5198, -115)), 3,
    1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0213 : BasePool := (.leaf ⟨((-1155, 3690, -4410), (-1710,
    -4515, -3330), (-5490, 630, 1965)), 0, 0, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0214 : BasePool := (.node gPool2p27_pool27Part0212
    gPool2p27_pool27Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0215 : BasePool := (.leaf ⟨((-3785, 3560, -2720), (3880,
    4385, 340), (2240, -1580, -5185)), 3, 0, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0216 : BasePool := (.leaf ⟨((-1155, 3690, 4410), (-1710,
    -4515, 3330), (5490, -630, 1965)), 0, 0, 12,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0217 : BasePool := (.node gPool2p27_pool27Part0215
    gPool2p27_pool27Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0218 : BasePool := (.node gPool2p27_pool27Part0214
    gPool2p27_pool27Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0219 : BasePool := (.node gPool2p27_pool27Part0211
    gPool2p27_pool27Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0220 : BasePool := (.node gPool2p27_pool27Part0204
    gPool2p27_pool27Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0221 : BasePool := (.leaf ⟨((-1535, -5360, 1820), (-80,
    -1865, -5560), (5660,
    -1480, 415)), 2, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0222 : BasePool := (.leaf ⟨((3645, -3546, 2922), (-4410,
    -3747, 954), (1290, -2790,
    -4995)), 0, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0223 : BasePool := (.node gPool2p27_pool27Part0221
    gPool2p27_pool27Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0224 : BasePool := (.leaf ⟨((-1005, 5778, 54), (4590,
    765,
    3570), (3510, 654,
    -4653)), 0, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0225 : BasePool := (.leaf ⟨((765, 2142, -5406), (990,
    5325,
    2250), (5730, -1206, 333)),
    0, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0226 : BasePool := (.node gPool2p27_pool27Part0224
    gPool2p27_pool27Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0227 : BasePool := (.node gPool2p27_pool27Part0223
    gPool2p27_pool27Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0228 : BasePool := (.leaf ⟨((-1965, 3798, -4014), (-4410,
    -3645, -1290), (-3330,
    2586, 4077)), 0, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0229 : BasePool := (.leaf ⟨((1255, -4340, 3740), (5540,
    1895, 340), (-1460, 3460,
    4505)), 2, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0230 : BasePool := (.node gPool2p27_pool27Part0228
    gPool2p27_pool27Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0231 : BasePool := (.leaf ⟨((-3315, 1530, 4590), (2214,
    5427, -210), (-4302, 1614,
    -3645)), 0, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0232 : BasePool := (.leaf ⟨((4275, 3510, 1950), (1638,
    -4125, 3834), (3666, -2250,
    -3987)), 0, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0233 : BasePool := (.node gPool2p27_pool27Part0231
    gPool2p27_pool27Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0234 : BasePool := (.node gPool2p27_pool27Part0230
    gPool2p27_pool27Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0235 : BasePool := (.node gPool2p27_pool27Part0227
    gPool2p27_pool27Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0236 : BasePool := (.leaf ⟨((-1683, 5610, -306), (-3894,
    -1395,
    -4158), (-4050, -990, 4125)), 0, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0237 : BasePool := (.leaf ⟨((-1965, -2142, 5094), (-5310,
    -765,
    -2370), (1530, -5406, -1683)), 0, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0238 : BasePool := (.node gPool2p27_pool27Part0236
    gPool2p27_pool27Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0239 : BasePool := (.leaf ⟨((-45, -5742, 1194), (1710,
    -1155,
    -5490), (5610, 306, 1683)), 0, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0240 : BasePool := (.leaf ⟨((-3315, 2214, 4302), (1530,
    5427, -1614),
    (-4590, 210, -3645)), 0, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0241 : BasePool := (.node gPool2p27_pool27Part0239
    gPool2p27_pool27Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0242 : BasePool := (.node gPool2p27_pool27Part0238
    gPool2p27_pool27Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0243 : BasePool := (.leaf ⟨((-1485, -210, -5670), (-210,
    5859, -162), (5670, 162, -1491)), 0, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0244 : BasePool := (.leaf ⟨((1097, -3304, 4720), (-3304,
    -4297,
    -2240), (4720, -2240, -2665)), 2, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0245 : BasePool := (.node gPool2p27_pool27Part0243
    gPool2p27_pool27Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0246 : BasePool := (.leaf ⟨((665, -4180, 4060), (-3572,
    -3521, -3040), (4604, -2128, -2945)), 2, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0247 : BasePool := (.leaf ⟨((4903, -3196, -380), (2404,
    4097,
    -3440), (2140, 2720, 4735)), 3, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0248 : BasePool := (.node gPool2p27_pool27Part0246
    gPool2p27_pool27Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0249 : BasePool := (.node gPool2p27_pool27Part0245
    gPool2p27_pool27Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0250 : BasePool := (.node gPool2p27_pool27Part0242
    gPool2p27_pool27Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0251 : BasePool := (.node gPool2p27_pool27Part0235
    gPool2p27_pool27Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0252 : BasePool := (.node gPool2p27_pool27Part0220
    gPool2p27_pool27Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0253 : BasePool := (.node gPool2p27_pool27Part0189
    gPool2p27_pool27Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0254 : BasePool := (.node gPool2p27_pool27Part0126
    gPool2p27_pool27Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0255 : BasePool := (.leaf ⟨((-2465, -5320, -140), (-952,
    289, 5780), (-5236, 2452, -985)), 3, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0256 : BasePool := (.leaf ⟨((5185, 1580, -2240), (1972,
    -5479, 700), (-1904, -1372, -5375)), 3, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0257 : BasePool := (.node gPool2p27_pool27Part0255
    gPool2p27_pool27Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0258 : BasePool := (.leaf ⟨((-2729, 4760, -2072), (2072,
    3145, 4496), (4760, 1360, -3145)), 3, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0259 : BasePool := (.leaf ⟨((-4711, -2900, -1948),
    (-3052,
    1825, 4664), (-1700, 4760, -2975)), 3, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0260 : BasePool := (.node gPool2p27_pool27Part0258
    gPool2p27_pool27Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0261 : BasePool := (.node gPool2p27_pool27Part0257
    gPool2p27_pool27Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0262 : BasePool := (.leaf ⟨((3415, -3640, -3080), (3976,
    4265, -632), (2632, -1720, 4951)), 3, 2,
    11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0263 : BasePool := (.leaf ⟨((-5705, -1360, 40), (784,
    -3145,
    4888), (-1112, 4760, 3241)), 3, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0264 : BasePool := (.node gPool2p27_pool27Part0262
    gPool2p27_pool27Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0265 : BasePool := (.leaf ⟨((-1025, 3740, -4400), (1276,
    4505, 3532), (5632, -340, -1601)), 3, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0266 : BasePool := (.leaf ⟨((-1825, -4760, 2900), (1624,
    2465, 5068), (-5332, 2380, 551)), 3, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0267 : BasePool := (.node gPool2p27_pool27Part0265
    gPool2p27_pool27Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0268 : BasePool := (.node gPool2p27_pool27Part0264
    gPool2p27_pool27Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0269 : BasePool := (.node gPool2p27_pool27Part0261
    gPool2p27_pool27Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0270 : BasePool := (.leaf ⟨((4769, 3400, 308), (-2408,
    2975,
    4444), (2420, -3740, 3815)), 3, 3, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0271 : BasePool := (.leaf ⟨((4505, 3460, 1460), (3196,
    -2335, -4328), (-1972, 4120, -3679)), 3, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0272 : BasePool := (.node gPool2p27_pool27Part0270
    gPool2p27_pool27Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0273 : BasePool := (.leaf ⟨((-4033, 4144, 980), (4256,
    3967,
    740), (-140, 1220, -5735)), 3, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0274 : BasePool := (.leaf ⟨((5185, -844, 2608), (-340,
    -5735, -1180), (2720, 892, -5119)), 3, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0275 : BasePool := (.node gPool2p27_pool27Part0273
    gPool2p27_pool27Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0276 : BasePool := (.node gPool2p27_pool27Part0272
    gPool2p27_pool27Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0277 : BasePool := (.leaf ⟨((-115, -2530, 5290), (5750,
    989,
    598), (-1150, 5198, 2461)), 2, 6, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0278 : BasePool := (.leaf ⟨((-1825, -2900, 4760), (-1900,
    -4385, -3400), (5240, -2600, 425)), 3, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0279 : BasePool := (.node gPool2p27_pool27Part0277
    gPool2p27_pool27Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0280 : BasePool := (.leaf ⟨((-4385, -1900, 3400), (-2900,
    -1825, -4760), (2600, -5240, 425)), 3, 0, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0281 : BasePool := (.leaf ⟨((4063, -2516, -3400), (-1684,
    -5287, 1900), (-3880, -340, -4385)), 2, 1, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0282 : BasePool := (.node gPool2p27_pool27Part0280
    gPool2p27_pool27Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0283 : BasePool := (.node gPool2p27_pool27Part0279
    gPool2p27_pool27Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0284 : BasePool := (.node gPool2p27_pool27Part0276
    gPool2p27_pool27Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0285 : BasePool := (.node gPool2p27_pool27Part0269
    gPool2p27_pool27Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0286 : BasePool := (.leaf ⟨((-1207, -5576, -1360),
    (-5176,
    457, 2720),
    (-2480, 1760, -5015)), 3, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0287 : BasePool := (.leaf ⟨((-3713, -4540, 16), (-1180,
    985,
    5660), (-4384,
    3580, -1537)), 3, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0288 : BasePool := (.node gPool2p27_pool27Part0286
    gPool2p27_pool27Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0289 : BasePool := (.leaf ⟨((-5695, 1360, -340), (-544,
    -833, 5780), (1292,
    5644, 935)), 3, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0290 : BasePool := (.leaf ⟨((2093, 5474, -230), (-5290,
    1955, -1610), (-1426, 782,
    5635)), 2, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0291 : BasePool := (.node gPool2p27_pool27Part0289
    gPool2p27_pool27Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0292 : BasePool := (.node gPool2p27_pool27Part0288
    gPool2p27_pool27Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0293 : BasePool := (.leaf ⟨((4505, -2788, -2516), (3140,
    641, 4912), (-2060,
    -5120, 1985)), 2, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0294 : BasePool := (.leaf ⟨((-473, -340, 5836), (-2740,
    5185, 80), (-5164, -2720,
    -577)), 3, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0295 : BasePool := (.node gPool2p27_pool27Part0293
    gPool2p27_pool27Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0296 : BasePool := (.leaf ⟨((-1055, -2104, -5372), (4840,
    -3295, 340), (-3140,
    -4372, 2329)), 3, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0297 : BasePool := (.leaf ⟨((-2975, -952, -4964), (-3400,
    4639, 1148), (3740, 3460,
    -2905)), 3, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0298 : BasePool := (.node gPool2p27_pool27Part0296
    gPool2p27_pool27Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0299 : BasePool := (.node gPool2p27_pool27Part0295
    gPool2p27_pool27Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0300 : BasePool := (.node gPool2p27_pool27Part0292
    gPool2p27_pool27Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0301 : BasePool := (.leaf ⟨((2329, -4828, 2380), (-5372,
    -1921,
    1360), (-340, -2720, -5185)), 3, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0302 : BasePool := (.leaf ⟨((5185, -1088, 2516), (-1360,
    -5695, 340),
    (2380, -884, -5287)), 2, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0303 : BasePool := (.node gPool2p27_pool27Part0301
    gPool2p27_pool27Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0304 : BasePool := (.leaf ⟨((-765, -990, 5730), (4590,
    -3651, -18),
    (3570, 4482, 1251)), 0, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0305 : BasePool := (.leaf ⟨((-799, -700, -5768), (-3332,
    4825, -124), (4760,
    3260, -1055)), 2, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0306 : BasePool := (.node gPool2p27_pool27Part0304
    gPool2p27_pool27Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0307 : BasePool := (.node gPool2p27_pool27Part0303
    gPool2p27_pool27Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0308 : BasePool := (.leaf ⟨((5185, 340, 2720), (2740,
    -473,
    -5164),
    (-80, 5836, -577)), 2, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0309 : BasePool := (.leaf ⟨((5735, -1220, 140), (1148,
    5089,
    -2680), (436,
    2648, 5215)), 3, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0310 : BasePool := (.node gPool2p27_pool27Part0308
    gPool2p27_pool27Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0311 : BasePool := (.leaf ⟨((1895, -5540, -340), (164,
    415,
    -5848), (5548,
    1880, 289)), 3, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0312 : BasePool := (.leaf ⟨((-289, -5780, -952), (-2452,
    985, -5236), (5320, 140,
    -2465)), 3, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0313 : BasePool := (.node gPool2p27_pool27Part0311
    gPool2p27_pool27Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0314 : BasePool := (.node gPool2p27_pool27Part0310
    gPool2p27_pool27Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0315 : BasePool := (.node gPool2p27_pool27Part0307
    gPool2p27_pool27Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0316 : BasePool := (.node gPool2p27_pool27Part0300
    gPool2p27_pool27Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0317 : BasePool := (.node gPool2p27_pool27Part0285
    gPool2p27_pool27Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0318 : BasePool := (.leaf ⟨((3565, 1610, -4370),
    (4370, -3059, 2438), (-1610, -4738, -3059)), 3, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0319 : BasePool := (.leaf ⟨((4275, 2490, 3150), (-450,
    -4275, 3990), (3990, -3150, -2925)), 0, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0320 : BasePool := (.node gPool2p27_pool27Part0318
    gPool2p27_pool27Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0321 : BasePool := (.leaf ⟨((799, 3332, -4760),
    (3332, -4199, -2380), (-4760, -2380, -2465)), 3, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0322 : BasePool := (.leaf ⟨((-5735, -1220, 140),
    (-340, 935, -5780), (1180, -5660, -985)), 2, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0323 : BasePool := (.node gPool2p27_pool27Part0321
    gPool2p27_pool27Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0324 : BasePool := (.node gPool2p27_pool27Part0320
    gPool2p27_pool27Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0325 : BasePool := (.leaf ⟨((-4275, -450,
    3990), (-1026, 5757, -450), (-3882, -1026, -4275)), 0, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0326 : BasePool := (.leaf ⟨((-675, 4854, 3222),
    (-4650, -2403, 2646), (3510, -2250, 4125)), 0, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0327 : BasePool := (.node gPool2p27_pool27Part0325
    gPool2p27_pool27Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0328 : BasePool := (.leaf ⟨((-2329, 3140, 4372),
    (5372, 1055, 2104), (340, 4840, -3295)), 2, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0329 : BasePool := (.leaf ⟨((-2465, 5320, 140), (-4760,
    -2273, 2564), (2380, 964, 5273)), 2, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0330 : BasePool := (.node gPool2p27_pool27Part0328
    gPool2p27_pool27Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0331 : BasePool := (.node gPool2p27_pool27Part0327
    gPool2p27_pool27Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0332 : BasePool := (.node gPool2p27_pool27Part0324
    gPool2p27_pool27Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0333 : BasePool := (.leaf ⟨((-289,
    -4652, 3560), (-340, -3545, -4660), (5848, -436, -95)), 3, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0334 : BasePool := (.leaf ⟨((115, -5750,
    -1150), (2530, -989, 5198), (-5290, -598, 2461)), 2, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0335 : BasePool := (.node gPool2p27_pool27Part0333
    gPool2p27_pool27Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0336 : BasePool := (.leaf ⟨((415, -1480,
    -5660), (-5560, -1865, 80), (-1820, 5360, -1535)), 3, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0337 : BasePool := (.leaf ⟨((4735, 3460, 80),
    (-380, 385, 5840), (3440, -4720, 535)), 2, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0338 : BasePool := (.node gPool2p27_pool27Part0336
    gPool2p27_pool27Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0339 : BasePool := (.node gPool2p27_pool27Part0335
    gPool2p27_pool27Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0340 : BasePool := (.leaf ⟨((3145, -1360,
    -4760), (-1040, -5695, 940), (-4840, 340, -3295)), 3, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0341 : BasePool := (.leaf ⟨((-985, 140, -5780),
    (-1180, 5735, 340), (5660, 1220, -935)), 2, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0342 : BasePool := (.node gPool2p27_pool27Part0340
    gPool2p27_pool27Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0343 : BasePool := (.leaf ⟨((-2215, 5380, 740),
    (-340, -935, 5780), (5420, 2140, 665)), 3, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0344 : BasePool := (.leaf ⟨((2397, -2754, -4590), (-4590,
    -3645, -210), (-2754, 3678, -3645)), 0, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0345 : BasePool := (.node gPool2p27_pool27Part0343
    gPool2p27_pool27Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0346 : BasePool := (.node gPool2p27_pool27Part0342
    gPool2p27_pool27Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0347 : BasePool := (.node gPool2p27_pool27Part0339
    gPool2p27_pool27Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0348 : BasePool := (.node gPool2p27_pool27Part0332
    gPool2p27_pool27Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0349 : BasePool := (.leaf ⟨((-333, -5730, -1206), (-5406,
    765, -2142), (2250, 990, -5325)), 0, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0350 : BasePool := (.leaf ⟨((1341,
    4770, -3138), (-3330, -1965, -4410), (-4638, 2790, 2259)), 0, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0351 : BasePool := (.node gPool2p27_pool27Part0349
    gPool2p27_pool27Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0352 : BasePool := (.leaf ⟨((5283, -2394, -870), (-2250,
    -5325, 990), (-1194, -558, -5715)), 0, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0353 : BasePool := (.leaf ⟨((5283, -1194, 2250), (-870,
    -5715, -990), (2394, 558, -5325)), 0, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0354 : BasePool := (.node gPool2p27_pool27Part0352
    gPool2p27_pool27Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0355 : BasePool := (.node gPool2p27_pool27Part0351
    gPool2p27_pool27Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0356 : BasePool := (.leaf ⟨((-4995, 1734, -2538), (-1290,
    3213, 4734), (2790, 4590, -2355)), 0, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0357 : BasePool := (.leaf ⟨((-765, 102, 5814), (-3990,
    -4275, -450), (4230, -4014, 627)), 0, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0358 : BasePool := (.node gPool2p27_pool27Part0356
    gPool2p27_pool27Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0359 : BasePool := (.leaf ⟨((3329, -4828, -80), (-1220,
    -935, 5660), (-4672, -3196, -1535)), 2, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0360 : BasePool := (.leaf ⟨((4225, 1600, 3740), (2992,
    2431,
    -4420), (-2756, 5092, 935)), 2, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0361 : BasePool := (.node gPool2p27_pool27Part0359
    gPool2p27_pool27Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0362 : BasePool := (.node gPool2p27_pool27Part0358
    gPool2p27_pool27Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0363 : BasePool := (.node gPool2p27_pool27Part0355
    gPool2p27_pool27Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0364 : BasePool := (.leaf ⟨((1631, 4340, 3592), (-4492,
    -1255, 3556), (3400, -3740, 2975)), 2, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0365 : BasePool := (.leaf ⟨((935, -5380, 2140), (-4828,
    -1921, -2720), (3196, -1328, -4735)), 2, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0366 : BasePool := (.node gPool2p27_pool27Part0364
    gPool2p27_pool27Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0367 : BasePool := (.leaf ⟨((-2657, -5224, 220), (5176,
    -2593, 940), (-740, 620, 5785)), 3, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0368 : BasePool := (.leaf ⟨((935, -4828, 3196), (3740,
    2975,
    3400), (-4420, 1496, 3553)), 2, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0369 : BasePool := (.node gPool2p27_pool27Part0367
    gPool2p27_pool27Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0370 : BasePool := (.node gPool2p27_pool27Part0366
    gPool2p27_pool27Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0371 : BasePool := (.leaf ⟨((2975, 740, -5000), (-3740,
    4225, -1600), (3400, 4000, 2615)), 2, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0372 : BasePool := (.leaf ⟨((-3645, -210, 4590), (-4410,
    -1485, -3570), (1290, -5670, 765)), 0, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0373 : BasePool := (.node gPool2p27_pool27Part0371
    gPool2p27_pool27Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0374 : BasePool := (.leaf ⟨((-1341, 1062, 5610), (5562,
    -1059, 1530), (1290, 5670, -765)), 0, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0375 : BasePool := (.leaf ⟨((-5325, 990, -2250), (2142,
    -765, -5406), (-1206, -5730, 333)), 0, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0376 : BasePool := (.node gPool2p27_pool27Part0374
    gPool2p27_pool27Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0377 : BasePool := (.node gPool2p27_pool27Part0373
    gPool2p27_pool27Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0378 : BasePool := (.node gPool2p27_pool27Part0370
    gPool2p27_pool27Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0379 : BasePool := (.node gPool2p27_pool27Part0363
    gPool2p27_pool27Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0380 : BasePool := (.node gPool2p27_pool27Part0348
    gPool2p27_pool27Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0381 : BasePool := (.node gPool2p27_pool27Part0317
    gPool2p27_pool27Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0382 : BasePool := (.leaf ⟨((-45, -3462, 4734), (2490,
    4275,
    3150), (-5310,
    2034, 1437)), 0, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0383 : BasePool := (.leaf ⟨((-5065, 1480, -2560), (-1480,
    3127, 4736), (2560, 4736,
    -2327)), 3, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0384 : BasePool := (.node gPool2p27_pool27Part0382
    gPool2p27_pool27Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0385 : BasePool := (.leaf ⟨((95, -1592, -5644), (-3160,
    -4769, 1292), (-4940,
    3020, -935)), 3, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0386 : BasePool := (.leaf ⟨((-2905, -1148, 4964), (-3460,
    4639, -952), (-3740, -3400,
    -2975)), 3, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0387 : BasePool := (.node gPool2p27_pool27Part0385
    gPool2p27_pool27Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0388 : BasePool := (.node gPool2p27_pool27Part0384
    gPool2p27_pool27Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0389 : BasePool := (.leaf ⟨((-1955, -5198, 1886), (3910,
    115, 4370),
    (-3910, 2714, 3427)), 2, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0390 : BasePool := (.leaf ⟨((4225, 1600, 3740), (-1808,
    5569, -340), (-3644,
    -908, 4505)), 2, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0391 : BasePool := (.node gPool2p27_pool27Part0389
    gPool2p27_pool27Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0392 : BasePool := (.leaf ⟨((5695, -544, -1292), (1360,
    3455, 4540), (340,
    -4708, 3481)), 3, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0393 : BasePool := (.leaf ⟨((935, 3196, -4828), (-2140,
    4735, 2720), (5380, 1328,
    1921)), 3, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0394 : BasePool := (.node gPool2p27_pool27Part0392
    gPool2p27_pool27Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0395 : BasePool := (.node gPool2p27_pool27Part0391
    gPool2p27_pool27Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0396 : BasePool := (.node gPool2p27_pool27Part0388
    gPool2p27_pool27Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0397 : BasePool := (.leaf ⟨((-1183, 1444, -5560), (-4444,
    3367,
    1820), (3640, 4580, 415)), 3, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0398 : BasePool := (.leaf ⟨((385, 2000, 5500), (3200,
    4543,
    -1876),
    (-4900, 3124, -793)), 3, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0399 : BasePool := (.node gPool2p27_pool27Part0397
    gPool2p27_pool27Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0400 : BasePool := (.leaf ⟨((1535, 5660, -80), (1820,
    -415,
    5560),
    (5360, -1480, -1865)), 2, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0401 : BasePool := (.leaf ⟨((385, -380, 5840), (3460,
    4735,
    80), (-4720,
    3440, 535)), 2, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0402 : BasePool := (.node gPool2p27_pool27Part0400
    gPool2p27_pool27Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0403 : BasePool := (.node gPool2p27_pool27Part0399
    gPool2p27_pool27Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0404 : BasePool := (.leaf ⟨((-4265, 3640, -1720), (1880,
    -415, -5540),
    (-3560, -4580, -865)), 2, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0405 : BasePool := (.leaf ⟨((-5661, -810, -1302), (-1530,
    3315, 4590),
    (102, 4770, -3411)), 0, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0406 : BasePool := (.node gPool2p27_pool27Part0404
    gPool2p27_pool27Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0407 : BasePool := (.leaf ⟨((3545, 3140, 3460), (-340,
    4505,
    -3740),
    (-4660, 2060, 2905)), 2, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0408 : BasePool := (.leaf ⟨((765, -5610, -1530), (5178,
    -45,
    2754), (-2646,
    -1710, 4947)), 0, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0409 : BasePool := (.node gPool2p27_pool27Part0407
    gPool2p27_pool27Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0410 : BasePool := (.node gPool2p27_pool27Part0406
    gPool2p27_pool27Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0411 : BasePool := (.node gPool2p27_pool27Part0403
    gPool2p27_pool27Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0412 : BasePool := (.node gPool2p27_pool27Part0396
    gPool2p27_pool27Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0413 : BasePool := (.leaf ⟨((5757, 774, 810), (-810,
    5805, 210), (-774, -318, 5805)), 0, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0414 : BasePool := (.leaf ⟨((765, -1530, 5610), (5670,
    -1059,
    -1062), (1290, 5562, 1341)), 0, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0415 : BasePool := (.node gPool2p27_pool27Part0413
    gPool2p27_pool27Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0416 : BasePool := (.leaf ⟨((5085, 54, -2922), (-1530,
    -4947,
    -2754), (-2490, 3150, -4275)), 0, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0417 : BasePool := (.leaf ⟨((-1921, 5372, 1360), (5540,
    1895, 340),
    (-128, 1396, -5695)), 2, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0418 : BasePool := (.node gPool2p27_pool27Part0416
    gPool2p27_pool27Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0419 : BasePool := (.node gPool2p27_pool27Part0415
    gPool2p27_pool27Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0420 : BasePool := (.leaf ⟨((5665, -980, 1160), (1388,
    5159,
    -2420), (-616, 2612, 5215)), 2, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0421 : BasePool := (.leaf ⟨((3145, -3440, 3560), (-2992,
    -4681,
    -1880), (3944, -808, -4265)), 2, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0422 : BasePool := (.node gPool2p27_pool27Part0420
    gPool2p27_pool27Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0423 : BasePool := (.leaf ⟨((-3161, -4580, -1852),
    (-1948,
    -865, 5464), (-4540, 3560, -1055)), 2, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0424 : BasePool := (.leaf ⟨((-289, 5000, 3052), (-952,
    2975,
    -4964), (-5780, -740, 665)), 2, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0425 : BasePool := (.node gPool2p27_pool27Part0423
    gPool2p27_pool27Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0426 : BasePool := (.node gPool2p27_pool27Part0422
    gPool2p27_pool27Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0427 : BasePool := (.node gPool2p27_pool27Part0419
    gPool2p27_pool27Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0428 : BasePool := (.leaf ⟨((-5215, -436,
    -2648), (-140, -5735, 1220), (-2680, 1148, 5089)), 2, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0429 : BasePool := (.leaf ⟨((-5833, 544, -280),
    (544, 3383, -4760), (-280, -4760, -3415)), 3, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0430 : BasePool := (.node gPool2p27_pool27Part0428
    gPool2p27_pool27Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0431 : BasePool := (.leaf ⟨((3175, 4100, 2740),
    (-388, -3041, 5000), (4916, -2888, -1375)), 3, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0432 : BasePool := (.leaf ⟨((-3017, 5000, -544), (2680,
    2135, 4760), (4256, 2200, -3383)), 4, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0433 : BasePool := (.node gPool2p27_pool27Part0431
    gPool2p27_pool27Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0434 : BasePool := (.node gPool2p27_pool27Part0430
    gPool2p27_pool27Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0435 : BasePool := (.leaf ⟨((935, 340, -5780),
    (-3796, -4385, -872), (-4372, 3880, -479)), 4, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0436 : BasePool := (.leaf ⟨((-1207, -824, 5680), (5576,
    1207, 1360), (-1360, 5680, 535)), 4, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0437 : BasePool := (.node gPool2p27_pool27Part0435
    gPool2p27_pool27Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0438 : BasePool := (.leaf ⟨((-1255, 1228, 5596), (1460,
    -5471, 1528), (5540, 1720, 865)), 4, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0439 : BasePool := (.leaf ⟨((-5635, -1150, 1150), (1150,
    115,
    5750), (-1150, 5750, 115)), 2, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0440 : BasePool := (.node gPool2p27_pool27Part0438
    gPool2p27_pool27Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0441 : BasePool := (.node gPool2p27_pool27Part0437
    gPool2p27_pool27Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0442 : BasePool := (.node gPool2p27_pool27Part0434
    gPool2p27_pool27Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0443 : BasePool := (.node gPool2p27_pool27Part0427
    gPool2p27_pool27Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0444 : BasePool := (.node gPool2p27_pool27Part0412
    gPool2p27_pool27Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0445 : BasePool := (.leaf ⟨((-865, -5540, -1720), (-100,
    1753, -5596), (5800, -796, -353)), 3, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0446 : BasePool := (.leaf ⟨((-3213, 3234, -3690), (-3570,
    1485, 4410), (3366, 4662, 1155)), 0, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0447 : BasePool := (.node gPool2p27_pool27Part0445
    gPool2p27_pool27Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0448 : BasePool := (.leaf ⟨((2355, 4986, 1998), (-810,
    -1827, 5514), (5310, -2490, -45)), 0, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0449 : BasePool := (.leaf ⟨((2355, -2538, -4734), (2790,
    4995, -1290), (4590, -1734, 3213)), 0, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0450 : BasePool := (.node gPool2p27_pool27Part0448
    gPool2p27_pool27Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0451 : BasePool := (.node gPool2p27_pool27Part0447
    gPool2p27_pool27Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0452 : BasePool := (.leaf ⟨((-5715, -102, 1314), (1290,
    765,
    5670), (-270, 5814, -723)), 0, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0453 : BasePool := (.leaf ⟨((745, 4960, 3040), (3040,
    -2945,
    4060), (4960, 1060, -2945)), 1, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0454 : BasePool := (.node gPool2p27_pool27Part0452
    gPool2p27_pool27Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0455 : BasePool := (.leaf ⟨((45, -5310, -2490), (-5610,
    -765, 1530), (-1710, 2370, -5085)), 0, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0456 : BasePool := (.leaf ⟨((4505, 3196, -1972), (3740,
    -4097, 1904), (-340, -2720, -5185)), 3, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0457 : BasePool := (.node gPool2p27_pool27Part0455
    gPool2p27_pool27Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0458 : BasePool := (.node gPool2p27_pool27Part0454
    gPool2p27_pool27Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0459 : BasePool := (.node gPool2p27_pool27Part0451
    gPool2p27_pool27Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0460 : BasePool := (.leaf ⟨((-985, -3820, 4340), (-4540,
    -2215, -2980), (3580, -3860, -2585)), 1,
    0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0461 : BasePool := (.leaf ⟨((-4275, -3990, -450), (102,
    -765, 5814), (-4014, 4230, 627)), 0, 3, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0462 : BasePool := (.node gPool2p27_pool27Part0460
    gPool2p27_pool27Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0463 : BasePool := (.leaf ⟨((5015, -1360, 2720), (-80,
    5185,
    2740), (-3040, -2380, 4415)), 1, 0, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0464 : BasePool := (.leaf ⟨((-985, -3580, 4540), (-4340,
    -2585, -2980), (3820, -3860, -2215)), 2, 0, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0465 : BasePool := (.node gPool2p27_pool27Part0463
    gPool2p27_pool27Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0466 : BasePool := (.node gPool2p27_pool27Part0462
    gPool2p27_pool27Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0467 : BasePool := (.leaf ⟨((5427, -1614, 1530), (210,
    -3645, -4590), (2214, 4302, -3315)),
    0, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0468 : BasePool := (.leaf ⟨((-765, -3570, 4590), (4434,
    2637, 2790), (-3762, 3834, 2355)), 0, 1, 8,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0469 : BasePool := (.node gPool2p27_pool27Part0467
    gPool2p27_pool27Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0470 : BasePool := (.leaf ⟨((573, 4914, -3150), (-3150,
    2925, 3990), (4914, 1302, 2925)), 0, 1, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0471 : BasePool := (.leaf ⟨((1683, 1530, -5406), (4806,
    -3315, 558), (-2910, -4590, -2205)), 0, 2, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0472 : BasePool := (.node gPool2p27_pool27Part0470
    gPool2p27_pool27Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0473 : BasePool := (.node gPool2p27_pool27Part0469
    gPool2p27_pool27Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0474 : BasePool := (.node gPool2p27_pool27Part0466
    gPool2p27_pool27Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0475 : BasePool := (.node gPool2p27_pool27Part0459
    gPool2p27_pool27Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0476 : BasePool := (.leaf ⟨((765, -3570, 4590), (5730,
    1251,
    18), (-990,
    4482, 3651)), 0, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0477 : BasePool := (.leaf ⟨((4385, 1580, -3560), (340,
    5185,
    2720), (3880, -2240,
    3785)), 2, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0478 : BasePool := (.node gPool2p27_pool27Part0476
    gPool2p27_pool27Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0479 : BasePool := (.leaf ⟨((-1055, -4540, -3560),
    (-3260,
    3455, -3440), (4760,
    1360, -3145)), 3, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0480 : BasePool := (.leaf ⟨((4995, -1290, 2790), (-1734,
    3213, 4590), (-2538, -4734,
    2355)), 0, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0481 : BasePool := (.node gPool2p27_pool27Part0479
    gPool2p27_pool27Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0482 : BasePool := (.node gPool2p27_pool27Part0478
    gPool2p27_pool27Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0483 : BasePool := (.leaf ⟨((3645, 210, -4590), (3678,
    -3645, 2754), (-2754,
    -4590, -2397)), 0, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0484 : BasePool := (.leaf ⟨((-2835, 210, -5130), (-4542,
    -2835, 2394), (-2394, 5130,
    1533)), 0, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0485 : BasePool := (.node gPool2p27_pool27Part0483
    gPool2p27_pool27Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0486 : BasePool := (.leaf ⟨((-723, -5670, -1314), (-5814,
    765, -102), (270, 1290,
    -5715)), 0, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0487 : BasePool := (.leaf ⟨((765, 5610, -1530), (5082,
    -1395, -2574), (-2826, -990,
    -5043)), 0, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0488 : BasePool := (.node gPool2p27_pool27Part0486
    gPool2p27_pool27Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0489 : BasePool := (.node gPool2p27_pool27Part0485
    gPool2p27_pool27Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0490 : BasePool := (.node gPool2p27_pool27Part0482
    gPool2p27_pool27Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0491 : BasePool := (.leaf ⟨((2403, 5310, 654), (5346,
    -2355,
    -522), (-210, 810, -5805)), 0, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0492 : BasePool := (.leaf ⟨((1629, 3978, -3990), (-522,
    -4029, -4230),
    (-5610, 1530, -765)), 0, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0493 : BasePool := (.node gPool2p27_pool27Part0491
    gPool2p27_pool27Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0494 : BasePool := (.leaf ⟨((627, 5814, -450), (4230,
    -765,
    -3990),
    (-4014, 102, -4275)), 0, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0495 : BasePool := (.leaf ⟨((2111, 4748, 2720), (5420,
    -2215, -340), (752,
    2636, -5185)), 1, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0496 : BasePool := (.node gPool2p27_pool27Part0494
    gPool2p27_pool27Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0497 : BasePool := (.node gPool2p27_pool27Part0493
    gPool2p27_pool27Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0498 : BasePool := (.leaf ⟨((4223, 3164, -2560), (3836,
    -4327, 980),
    (-1360, -2380, -5185)), 1, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0499 : BasePool := (.leaf ⟨((-257, -5840, -476), (5600,
    -385, 1700),
    (-1724, -380, 5593)), 1, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0500 : BasePool := (.node gPool2p27_pool27Part0498
    gPool2p27_pool27Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0501 : BasePool := (.leaf ⟨((-4385, 760, 3820), (2776,
    -3425, 3868),
    (2732, 4700, 2201)), 1, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0502 : BasePool := (.leaf ⟨((2273, -5320, -964), (-4760,
    -2465, 2380), (-2564,
    -140, -5273)), 1, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0503 : BasePool := (.node gPool2p27_pool27Part0501
    gPool2p27_pool27Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0504 : BasePool := (.node gPool2p27_pool27Part0500
    gPool2p27_pool27Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0505 : BasePool := (.node gPool2p27_pool27Part0497
    gPool2p27_pool27Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0506 : BasePool := (.node gPool2p27_pool27Part0490
    gPool2p27_pool27Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0507 : BasePool := (.node gPool2p27_pool27Part0475
    gPool2p27_pool27Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0508 : BasePool := (.node gPool2p27_pool27Part0444
    gPool2p27_pool27Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0509 : BasePool := (.node gPool2p27_pool27Part0381
    gPool2p27_pool27Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p27_pool27Part0510 : BasePool := (.node gPool2p27_pool27Part0254
    gPool2p27_pool27Part0509)

/-- Generated certificate root. -/
noncomputable def pool27 : BasePool := gPool2p27_pool27Part0510

theorem pool27_ok : poolValid 17 23 dirs17 dirs23 pool27 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
