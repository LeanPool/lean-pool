/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p14 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool14` for the quad geo pool2p14 case. -/
noncomputable abbrev gPool2p14_pool14Part0000 : BasePool := (.leaf ⟨((535, 3440, 4720), (4720,
    2537,
    -2384), (-3440, 4016, -2537)), 3, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0001 : BasePool := (.leaf ⟨((4415, -2252, -3136), (-3820,
    -3239,
    -3052), (-560, 4340, -3905)), 3, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0002 : BasePool := (.node gPool2p14_pool14Part0000
    gPool2p14_pool14Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0003 : BasePool := (.leaf ⟨((1975, 5096, 2128), (-4760,
    425,
    3400), (2800, -2872, 4279)), 3, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0004 : BasePool := (.leaf ⟨((-3145, -3944, -2992), (3560,
    -4265, 1880),
    (-3440, -808, 4681)), 3, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0005 : BasePool := (.node gPool2p14_pool14Part0003
    gPool2p14_pool14Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0006 : BasePool := (.node gPool2p14_pool14Part0002
    gPool2p14_pool14Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0007 : BasePool := (.leaf ⟨((3175, 4652, 1636), (3700,
    -961,
    -4448), (-3260, 3440, -3455)), 3, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0008 : BasePool := (.leaf ⟨((4385, -1580, 3560), (2900,
    4903,
    -1396), (-2600, 2804, 4447)), 3, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0009 : BasePool := (.node gPool2p14_pool14Part0007
    gPool2p14_pool14Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0010 : BasePool := (.leaf ⟨((5735, 892, -844), (-1180,
    5119,
    -2608), (340, 2720, 5185)), 3, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0011 : BasePool := (.leaf ⟨((1895, 1396, 5372), (340,
    -5695,
    1360),
    (5540, -128, -1921)), 3, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0012 : BasePool := (.node gPool2p14_pool14Part0010
    gPool2p14_pool14Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0013 : BasePool := (.node gPool2p14_pool14Part0009
    gPool2p14_pool14Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0014 : BasePool := (.node gPool2p14_pool14Part0006
    gPool2p14_pool14Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0015 : BasePool := (.leaf ⟨((-5735, 476, 1132), (740,
    -2975, 5000), (980, 5032, 2849)), 3, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0016 : BasePool := (.leaf ⟨((-4865, -2212, 2416), (-1220,
    -2791,
    -5012), (3040, -4660, 1855)), 3, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0017 : BasePool := (.node gPool2p14_pool14Part0015
    gPool2p14_pool14Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0018 : BasePool := (.leaf ⟨((2215, 740, 5380), (-2980,
    5023,
    536), (-4540, -2936, 2273)), 3, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0019 : BasePool := (.leaf ⟨((-1705, -2168, -5176), (760,
    -5449, 2032),
    (-5560, -80, 1865)), 3, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0020 : BasePool := (.node gPool2p14_pool14Part0018
    gPool2p14_pool14Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0021 : BasePool := (.node gPool2p14_pool14Part0017
    gPool2p14_pool14Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0022 : BasePool := (.leaf ⟨((2585, 940, 5180), (4340,
    -3647,
    -1504), (2980, 4496, -2303)), 3, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0023 : BasePool := (.leaf ⟨((-4385, 3512, 1684), (-520,
    -3041, 4988),
    (3860, 3580, 2585)), 3, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0024 : BasePool := (.node gPool2p14_pool14Part0022
    gPool2p14_pool14Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0025 : BasePool := (.leaf ⟨((-3425, -3748, -2936),
    (-4700,
    3239,
    1348), (760, 3140, -4895)), 3, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0026 : BasePool := (.leaf ⟨((5705, -848, 1064), (-1360,
    -3689, 4352),
    (40, -4480, -3785)), 3, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0027 : BasePool := (.node gPool2p14_pool14Part0025
    gPool2p14_pool14Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0028 : BasePool := (.node gPool2p14_pool14Part0024
    gPool2p14_pool14Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0029 : BasePool := (.node gPool2p14_pool14Part0021
    gPool2p14_pool14Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0030 : BasePool := (.node gPool2p14_pool14Part0014
    gPool2p14_pool14Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0031 : BasePool := (.leaf ⟨((2975, 4828,
    1496), (1700, 679, -5572), (-4760, 3260, -1055)), 3, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0032 : BasePool := (.leaf ⟨((935, 5260, 2420),
    (-340, 2497, -5296), (-5780, 704, 703)), 3, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0033 : BasePool := (.node gPool2p14_pool14Part0031
    gPool2p14_pool14Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0034 : BasePool := (.leaf ⟨((2975, 4216, -2788),
    (4760, -3425, -100), (-1700, -2212, -5159)), 3, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0035 : BasePool := (.leaf ⟨((3145, 4760, -1360),
    (2072, -2729, -4760), (-4496, 2072, -3145)), 4, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0036 : BasePool := (.node gPool2p14_pool14Part0034
    gPool2p14_pool14Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0037 : BasePool := (.node gPool2p14_pool14Part0033
    gPool2p14_pool14Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0038 : BasePool := (.leaf ⟨((4225,
    -1600, 3740), (1808, 5569, 340), (-3644, 908, 4505)), 4, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0039 : BasePool := (.leaf ⟨((-1225, -3200,
    -4760), (-4352, 3689, -1360), (3736, 3248, -3145)), 4, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0040 : BasePool := (.node gPool2p14_pool14Part0038
    gPool2p14_pool14Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0041 : BasePool := (.leaf ⟨((-3895,
    -3560, 2560), (4328, -3671, 1480), (704, 2872, 5065)), 4, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0042 : BasePool := (.leaf ⟨((-1753, -5204,
    -2060), (-1396, 2497, -5120), (5420, -1040, -1985)), 4, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0043 : BasePool := (.node gPool2p14_pool14Part0041
    gPool2p14_pool14Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0044 : BasePool := (.node gPool2p14_pool14Part0040
    gPool2p14_pool14Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0045 : BasePool := (.node gPool2p14_pool14Part0037
    gPool2p14_pool14Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0046 : BasePool := (.leaf ⟨((2201, 3868, 3820), (-4700,
    3425, -760), (-2732, -2776, 4385)), 4, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0047 : BasePool := (.leaf ⟨((4289, 52, 4000), (620, 5785,
    -740), (-3952, 964, 4225)), 4, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0048 : BasePool := (.node gPool2p14_pool14Part0046
    gPool2p14_pool14Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0049 : BasePool := (.leaf ⟨((-5287, 1684, 1900), (2516,
    4063, 3400), (-340, 3880, -4385)), 4, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0050 : BasePool := (.leaf ⟨((5695, -340, -1360), (1292,
    3481, 4540), (544, -4708, 3455)), 4, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0051 : BasePool := (.node gPool2p14_pool14Part0049
    gPool2p14_pool14Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0052 : BasePool := (.node gPool2p14_pool14Part0048
    gPool2p14_pool14Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0053 : BasePool := (.leaf ⟨((-5185, -80, 2740), (-1088,
    5441, -1900), (-2516, -2188, -4825)), 4, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0054 : BasePool := (.leaf ⟨((4769, 3400, -308), (-2408,
    2975, -4444), (-2420, 3740, 3815)), 4, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0055 : BasePool := (.node gPool2p14_pool14Part0053
    gPool2p14_pool14Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0056 : BasePool := (.leaf ⟨((-4151, -3400, -2368), (2632,
    425, -5224), (3200, -4760, 1225)), 4, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0057 : BasePool := (.leaf ⟨((4841, -2720, 1888), (-1888,
    -5015, -2384), (2720, 1360, -5015)), 4, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0058 : BasePool := (.node gPool2p14_pool14Part0056
    gPool2p14_pool14Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0059 : BasePool := (.node gPool2p14_pool14Part0055
    gPool2p14_pool14Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0060 : BasePool := (.node gPool2p14_pool14Part0052
    gPool2p14_pool14Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0061 : BasePool := (.node gPool2p14_pool14Part0045
    gPool2p14_pool14Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0062 : BasePool := (.node gPool2p14_pool14Part0030
    gPool2p14_pool14Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0063 : BasePool := (.leaf ⟨((-4417, 3820, 544), (-140,
    -985,
    5780), (3856, 4340,
    833)), 4, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0064 : BasePool := (.leaf ⟨((1855, -2560, 4940), (-1904,
    -5185, -1972), (5228, -980,
    -2471)), 4, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0065 : BasePool := (.node gPool2p14_pool14Part0063
    gPool2p14_pool14Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0066 : BasePool := (.leaf ⟨((3479, -3200, 3472), (-128,
    -4375, -3904), (4720, 2240,
    -2665)), 4, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0067 : BasePool := (.leaf ⟨((-4265, 3560, 1880), (-3944,
    -3145, -2992), (-808, -3440,
    4681)), 4, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0068 : BasePool := (.node gPool2p14_pool14Part0066
    gPool2p14_pool14Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0069 : BasePool := (.node gPool2p14_pool14Part0065
    gPool2p14_pool14Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0070 : BasePool := (.leaf ⟨((5705, -560, 1240), (656,
    5815,
    -392), (-1192,
    520, 5719)), 4, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0071 : BasePool := (.leaf ⟨((4279, -2320, 3272), (-3728,
    -535, 4496), (-1480, -5360,
    -1865)), 4, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0072 : BasePool := (.node gPool2p14_pool14Part0070
    gPool2p14_pool14Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0073 : BasePool := (.leaf ⟨((4505, -3740, 340), (-1276,
    -1025, 5632), (-3532,
    -4400, -1601)), 4, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0074 : BasePool := (.leaf ⟨((2663, -3260, 4084), (-3460,
    2335, 4120), (-3916, -4280,
    -863)), 4, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0075 : BasePool := (.node gPool2p14_pool14Part0073
    gPool2p14_pool14Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0076 : BasePool := (.node gPool2p14_pool14Part0072
    gPool2p14_pool14Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0077 : BasePool := (.node gPool2p14_pool14Part0069
    gPool2p14_pool14Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0078 : BasePool := (.leaf ⟨((-4057, -2420, -3476), (2860,
    1985,
    -4720), (3124, -4960, -193)), 4, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0079 : BasePool := (.leaf ⟨((-4583, 1460, 3356), (-340,
    5185,
    -2720), (-3644, -2320, -3967)), 4, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0080 : BasePool := (.node gPool2p14_pool14Part0078
    gPool2p14_pool14Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0081 : BasePool := (.leaf ⟨((4063, 620, 4184), (-340,
    -5735, 1180), (4216, -1060, -3937)), 4, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0082 : BasePool := (.leaf ⟨((-2975, 3740, -3400), (4964,
    2905,
    -1148), (952, -3460, -4639)), 4, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0083 : BasePool := (.node gPool2p14_pool14Part0081
    gPool2p14_pool14Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0084 : BasePool := (.node gPool2p14_pool14Part0080
    gPool2p14_pool14Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0085 : BasePool := (.leaf ⟨((-4777, 1720, -2936),
    (3400, 2615, -4000), (136, -4960, -3127)), 4, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0086 : BasePool := (.leaf ⟨((-3553, 4420, -1496),
    (1220, -935, -5660), (-4504, -3740, -353)), 4, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0087 : BasePool := (.node gPool2p14_pool14Part0085
    gPool2p14_pool14Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0088 : BasePool := (.leaf ⟨((551, 2380, 5332),
    (-5068, -2465, 1624), (2900, -4760, 1825)), 4, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0089 : BasePool := (.leaf ⟨((4351, 3140, -2368), (3932,
    -3545, 2524), (-80, -3460, -4735)), 4, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0090 : BasePool := (.node gPool2p14_pool14Part0088
    gPool2p14_pool14Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0091 : BasePool := (.node gPool2p14_pool14Part0087
    gPool2p14_pool14Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0092 : BasePool := (.node gPool2p14_pool14Part0084
    gPool2p14_pool14Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0093 : BasePool := (.node gPool2p14_pool14Part0077
    gPool2p14_pool14Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0094 : BasePool := (.leaf ⟨((2399, 1720, 5068), (-2632,
    5215, -524), (-4660, -2060, 2905)), 4, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0095 : BasePool := (.leaf ⟨((1985, 2860, 4720), (-4084,
    4135, -788), (-3712, -3020, 3391)), 4, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0096 : BasePool := (.node gPool2p14_pool14Part0094
    gPool2p14_pool14Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0097 : BasePool := (.leaf ⟨((-4865, 3260, 320), (-3164,
    -4825, 1052), (848, 700, 5761)), 4, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0098 : BasePool := (.leaf ⟨((4097, -3440, 2404), (-2720,
    -4735, -2140), (3196, 380, -4903)), 4, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0099 : BasePool := (.node gPool2p14_pool14Part0097
    gPool2p14_pool14Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0100 : BasePool := (.node gPool2p14_pool14Part0096
    gPool2p14_pool14Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0101 : BasePool := (.leaf ⟨((4097, 1540, 3904), (-3740,
    3815, 2420), (-1904, -4180, 3647)), 4, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0102 : BasePool := (.leaf ⟨((-799, 700, -5768), (3332,
    4825,
    124), (4760, -3260, -1055)), 4, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0103 : BasePool := (.node gPool2p14_pool14Part0101
    gPool2p14_pool14Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0104 : BasePool := (.leaf ⟨((217, -5356, -2380), (5644,
    833,
    -1360), (1580, -2240, 5185)), 4, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0105 : BasePool := (.leaf ⟨((4415, -2720, 2740), (-3728,
    -1921, 4100), (-1004, -4828, -3175)), 4, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0106 : BasePool := (.node gPool2p14_pool14Part0104
    gPool2p14_pool14Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0107 : BasePool := (.node gPool2p14_pool14Part0103
    gPool2p14_pool14Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0108 : BasePool := (.node gPool2p14_pool14Part0100
    gPool2p14_pool14Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0109 : BasePool := (.leaf ⟨((2791, -2788, 4340), (-4900,
    -2975, 1240), (1612, -4216, -3745)), 4, 4,
    2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0110 : BasePool := (.leaf ⟨((-4951, 1768, -2600), (-2600,
    425, 5240), (1768, 5576, 425)), 4, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0111 : BasePool := (.node gPool2p14_pool14Part0109
    gPool2p14_pool14Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0112 : BasePool := (.leaf ⟨((1831, 1292, 5420), (940,
    -5695,
    1040), (5492, 544, -1985)), 4, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0113 : BasePool := (.leaf ⟨((4735, 2720, -2140), (-1328,
    -1921, -5380), (-3196, 4828, -935)), 4, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0114 : BasePool := (.node gPool2p14_pool14Part0112
    gPool2p14_pool14Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0115 : BasePool := (.node gPool2p14_pool14Part0111
    gPool2p14_pool14Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0116 : BasePool := (.leaf ⟨((3895, -2560, 3560), (4352,
    2839, -2720), (-536, 4448, 3785)), 4, 4, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0117 : BasePool := (.leaf ⟨((4199, -3332, 2380), (1820,
    -1535, -5360), (3668, 4576, -65)), 4, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0118 : BasePool := (.node gPool2p14_pool14Part0116
    gPool2p14_pool14Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0119 : BasePool := (.leaf ⟨((4769, -1592, -3020), (3160,
    95,
    4940), (-1292, -5644, 935)), 4, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0120 : BasePool := (.leaf ⟨((-4711, 1948, -2900), (-1700,
    2975, 4760), (3052, 4664, -1825)), 4, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0121 : BasePool := (.node gPool2p14_pool14Part0119
    gPool2p14_pool14Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0122 : BasePool := (.node gPool2p14_pool14Part0118
    gPool2p14_pool14Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0123 : BasePool := (.node gPool2p14_pool14Part0115
    gPool2p14_pool14Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0124 : BasePool := (.node gPool2p14_pool14Part0108
    gPool2p14_pool14Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0125 : BasePool := (.node gPool2p14_pool14Part0093
    gPool2p14_pool14Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0126 : BasePool := (.node gPool2p14_pool14Part0062
    gPool2p14_pool14Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0127 : BasePool := (.leaf ⟨((-4639, -248, 3580), (-3560,
    1055, -4540),
    (-452, -5764, -985)), 4, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0128 : BasePool := (.leaf ⟨((-5159, 2612, 980), (2420,
    5215,
    -1160), (-1388,
    -616, -5665)), 4, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0129 : BasePool := (.node gPool2p14_pool14Part0127
    gPool2p14_pool14Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0130 : BasePool := (.leaf ⟨((-5737, 1216, -80), (1216,
    5687,
    -760), (-80,
    -760, -5815)), 4, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0131 : BasePool := (.leaf ⟨((-4697, -3004, 1820), (-604,
    -2303, -5360), (3460,
    -4480, 1535)), 4, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0132 : BasePool := (.node gPool2p14_pool14Part0130
    gPool2p14_pool14Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0133 : BasePool := (.node gPool2p14_pool14Part0129
    gPool2p14_pool14Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0134 : BasePool := (.leaf ⟨((-4417, 3856, -140), (544,
    833,
    5780),
    (3820, 4340, -985)), 4, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0135 : BasePool := (.leaf ⟨((-4505, 3140, 2060), (2788,
    641,
    5120), (2516,
    4912, -1985)), 4, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0136 : BasePool := (.node gPool2p14_pool14Part0134
    gPool2p14_pool14Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0137 : BasePool := (.leaf ⟨((-3553, 4504, -1220), (-1496,
    353, 5660),
    (4420, 3740, 935)), 4, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0138 : BasePool := (.leaf ⟨((-2023, -4436, -3260),
    (-5236,
    2623, -320), (1700,
    2800, -4865)), 4, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0139 : BasePool := (.node gPool2p14_pool14Part0137
    gPool2p14_pool14Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0140 : BasePool := (.node gPool2p14_pool14Part0136
    gPool2p14_pool14Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0141 : BasePool := (.node gPool2p14_pool14Part0133
    gPool2p14_pool14Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0142 : BasePool := (.leaf ⟨((289, -2452, -5320), (-5780,
    -985, 140), (-952, 5236, -2465)), 4, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0143 : BasePool := (.leaf ⟨((4505, 2788, -2516), (3460,
    -4609,
    1088), (-1460, -2320, -5185)), 4, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0144 : BasePool := (.node gPool2p14_pool14Part0142
    gPool2p14_pool14Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0145 : BasePool := (.leaf ⟨((-3905, -3808, 2156), (-560,
    -2431, -5308), (4340, -3740, 1255)), 4, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0146 : BasePool := (.leaf ⟨((-4825, -3332, 124), (-700,
    799,
    -5768), (3260, -4760, -1055)), 4, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0147 : BasePool := (.node gPool2p14_pool14Part0145
    gPool2p14_pool14Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0148 : BasePool := (.node gPool2p14_pool14Part0144
    gPool2p14_pool14Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0149 : BasePool := (.leaf ⟨((-5015, -1360, 2720),
    (-2480, -1207, -5176), (1760, -5576, 457)), 4, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0150 : BasePool := (.leaf ⟨((2465, 952, 5236), (-5320,
    289, 2452), (140, -5780, 985)), 4, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0151 : BasePool := (.node gPool2p14_pool14Part0149
    gPool2p14_pool14Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0152 : BasePool := (.leaf ⟨((5215, -2380, -1240), (2060,
    5287, -1484), (1720, 884, 5537)), 4, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0153 : BasePool := (.leaf ⟨((5375, 1372, -1904), (-700,
    5479,
    1972), (2240, -1580, 5185)), 4, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0154 : BasePool := (.node gPool2p14_pool14Part0152
    gPool2p14_pool14Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0155 : BasePool := (.node gPool2p14_pool14Part0151
    gPool2p14_pool14Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0156 : BasePool := (.node gPool2p14_pool14Part0148
    gPool2p14_pool14Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0157 : BasePool := (.node gPool2p14_pool14Part0141
    gPool2p14_pool14Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0158 : BasePool := (.leaf ⟨((-4865,
    -2800, 1700), (3040, -4993, 476), (1220, 1276, 5593)), 4, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0159 : BasePool := (.leaf ⟨((-1705, -632,
    -5576), (-5560, -599, 1768), (-760, 5800, -425)), 4, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0160 : BasePool := (.node gPool2p14_pool14Part0158
    gPool2p14_pool14Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0161 : BasePool := (.leaf ⟨((4735, 380,
    3440), (-2140, 4903, 2404), (-2720, -3196, 4097)), 4, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0162 : BasePool := (.leaf ⟨((-745, -5408,
    -2144), (3040, 1481, -4792), (4960, -1720, 2615)), 4, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0163 : BasePool := (.node gPool2p14_pool14Part0161
    gPool2p14_pool14Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0164 : BasePool := (.node gPool2p14_pool14Part0160
    gPool2p14_pool14Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0165 : BasePool := (.leaf ⟨((2335, 3260, 4280), (-3460,
    -2663, 3916), (4120, -4084, 863)), 4, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0166 : BasePool := (.leaf ⟨((4265,
    3976, -632), (-3640, 3415, -3080), (-1720, 2632, 4951)), 4, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0167 : BasePool := (.node gPool2p14_pool14Part0165
    gPool2p14_pool14Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0168 : BasePool := (.leaf ⟨((-3145, 2992, -3944), (3440,
    4681, 808), (3560, -1880, -4265)), 4, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0169 : BasePool := (.leaf ⟨((385, -4720, -3460), (3200,
    3073, -3836), (4900, -1636, 2777)), 4, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0170 : BasePool := (.node gPool2p14_pool14Part0168
    gPool2p14_pool14Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0171 : BasePool := (.node gPool2p14_pool14Part0167
    gPool2p14_pool14Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0172 : BasePool := (.node gPool2p14_pool14Part0164
    gPool2p14_pool14Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0173 : BasePool := (.leaf ⟨((-65, -1312, -5716), (-5680,
    -1409, 388), (-1460, 5540, -1255)), 4, 5,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0174 : BasePool := (.leaf ⟨((3895, -1312, 4184), (-3040,
    -4841, 1312), (3160, -3040, -3895)), 4, 5, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0175 : BasePool := (.node gPool2p14_pool14Part0173
    gPool2p14_pool14Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0176 : BasePool := (.leaf ⟨((5695, 1292, -544), (-340,
    3481,
    4708), (1360, -4540, 3455)), 4, 5, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0177 : BasePool := (.leaf ⟨((-2465, -5068, -1624), (2380,
    551, -5332), (4760, -2900, 1825)), 4, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0178 : BasePool := (.node gPool2p14_pool14Part0176
    gPool2p14_pool14Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0179 : BasePool := (.node gPool2p14_pool14Part0175
    gPool2p14_pool14Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0180 : BasePool := (.leaf ⟨((935, 4372, 3796), (5780,
    -479,
    -872), (-340, 3880, -4385)), 4, 5, 17,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0181 : BasePool := (.leaf ⟨((3895, 536, 4352), (-3560,
    3785,
    2720), (-2560, -4448, 2839)), 4, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0182 : BasePool := (.node gPool2p14_pool14Part0180
    gPool2p14_pool14Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0183 : BasePool := (.leaf ⟨((4505, -2516, 2788), (-1460,
    -5185, -2320), (3460, 1088, -4609)), 4, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0184 : BasePool := (.leaf ⟨((-3905, -3136, -3052), (-560,
    4415, -3820), (4340, -2252, -3239)), 4, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0185 : BasePool := (.node gPool2p14_pool14Part0183
    gPool2p14_pool14Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0186 : BasePool := (.node gPool2p14_pool14Part0182
    gPool2p14_pool14Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0187 : BasePool := (.node gPool2p14_pool14Part0179
    gPool2p14_pool14Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0188 : BasePool := (.node gPool2p14_pool14Part0172
    gPool2p14_pool14Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0189 : BasePool := (.node gPool2p14_pool14Part0157
    gPool2p14_pool14Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0190 : BasePool := (.leaf ⟨((-5015, -2992, -544), (-2480,
    4631, -2608), (1760,
    -2000, -5225)), 4, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0191 : BasePool := (.leaf ⟨((-5185, 340, -2720), (-1460,
    4583, 3356), (2320, 3644,
    -3967)), 4, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0192 : BasePool := (.node gPool2p14_pool14Part0190
    gPool2p14_pool14Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0193 : BasePool := (.leaf ⟨((-4385, 872, -3796), (-3880,
    -479, 4372), (340, 5780,
    935)), 4, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0194 : BasePool := (.leaf ⟨((2335, 4280, 3260), (4120,
    863,
    -4084), (-3460, 3916, -2663)),
    4, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0195 : BasePool := (.node gPool2p14_pool14Part0193
    gPool2p14_pool14Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0196 : BasePool := (.node gPool2p14_pool14Part0192
    gPool2p14_pool14Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0197 : BasePool := (.leaf ⟨((5735, -620, 1060), (-340,
    4063,
    4216), (-1180, -4184,
    3937)), 4, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0198 : BasePool := (.leaf ⟨((-2585, -4708, -2356), (220,
    -2719, 5192), (-5260, 2200, 1375)),
    4, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0199 : BasePool := (.node gPool2p14_pool14Part0197
    gPool2p14_pool14Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0200 : BasePool := (.leaf ⟨((-3785, -4120, 1760), (3560,
    -1367, 4456), (-2720, 3944,
    3383)), 4, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0201 : BasePool := (.leaf ⟨((4385, -1580, -3560), (2900,
    4903, 1396), (2600, -2804,
    4447)), 4, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0202 : BasePool := (.node gPool2p14_pool14Part0200
    gPool2p14_pool14Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0203 : BasePool := (.node gPool2p14_pool14Part0199
    gPool2p14_pool14Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0204 : BasePool := (.node gPool2p14_pool14Part0196
    gPool2p14_pool14Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0205 : BasePool := (.leaf ⟨((-1055, 248, -5764), (3560,
    4639,
    -452), (4540, -3580, -985)), 4, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0206 : BasePool := (.leaf ⟨((-425, 1064, -5752), (4760,
    3415, 280),
    (3400, -4648, -1111)), 4, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0207 : BasePool := (.node gPool2p14_pool14Part0205
    gPool2p14_pool14Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0208 : BasePool := (.leaf ⟨((-4505, 236, -3748), (-340,
    -5855, 40),
    (-3740, 248, 4511)), 4, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0209 : BasePool := (.leaf ⟨((5015, -2480, -1760), (-1360,
    1207, -5576), (2720,
    5176, 457)), 4, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0210 : BasePool := (.node gPool2p14_pool14Part0208
    gPool2p14_pool14Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0211 : BasePool := (.node gPool2p14_pool14Part0207
    gPool2p14_pool14Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0212 : BasePool := (.leaf ⟨((5695, -1396, 128), (-340,
    -1895, -5540),
    (1360, 5372, -1921)), 4, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0213 : BasePool := (.leaf ⟨((3519, 0, -4692), (0, -5865,
    0),
    (-4692, 0,
    -3519)), 0, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0214 : BasePool := (.node gPool2p14_pool14Part0212
    gPool2p14_pool14Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0215 : BasePool := (.leaf ⟨((-4301, -782, 3910), (-3910,
    1955, -3910), (-782,
    -5474, -1955)), 1, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0216 : BasePool := (.leaf ⟨((-4301, -782, -3910), (-3910,
    1955, 3910), (782, 5474,
    -1955)), 2, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0217 : BasePool := (.node gPool2p14_pool14Part0215
    gPool2p14_pool14Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0218 : BasePool := (.node gPool2p14_pool14Part0214
    gPool2p14_pool14Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0219 : BasePool := (.node gPool2p14_pool14Part0211
    gPool2p14_pool14Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0220 : BasePool := (.node gPool2p14_pool14Part0204
    gPool2p14_pool14Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0221 : BasePool := (.leaf ⟨((3105, 4692, -1656), (-4140,
    3519, 2208), (2760, 0, 5175)), 0, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0222 : BasePool := (.leaf ⟨((-5175, -2208, -1656), (0,
    -3519, 4692),
    (-2760, 4140, 3105)), 0, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0223 : BasePool := (.node gPool2p14_pool14Part0221
    gPool2p14_pool14Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0224 : BasePool := (.leaf ⟨((-3519, -4692, 0), (4140,
    -3105,
    -2760),
    (2208, -1656, 5175)), 0, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0225 : BasePool := (.leaf ⟨((-3565, -4370, -1610), (2530,
    -115, -5290), (3910,
    -3910, 1955)), 4, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0226 : BasePool := (.node gPool2p14_pool14Part0224
    gPool2p14_pool14Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0227 : BasePool := (.node gPool2p14_pool14Part0223
    gPool2p14_pool14Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0228 : BasePool := (.leaf ⟨((-4071, 4140, -828), (828,
    -345,
    -5796),
    (-4140, -4140, -345)), 0, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0229 : BasePool := (.leaf ⟨((-3105, 4140, 2760), (-276,
    3105, -4968),
    (-4968, -2760, -1449)), 0, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0230 : BasePool := (.node gPool2p14_pool14Part0228
    gPool2p14_pool14Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0231 : BasePool := (.leaf ⟨((3315, 2754, -3978), (4590,
    -3315,
    1530), (-1530, -3978, -4029)), 0, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0232 : BasePool := (.leaf ⟨((5695, 1360, 340), (-1360,
    5015,
    2720),
    (340, -2720, 5185)), 1, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0233 : BasePool := (.node gPool2p14_pool14Part0231
    gPool2p14_pool14Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0234 : BasePool := (.node gPool2p14_pool14Part0230
    gPool2p14_pool14Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0235 : BasePool := (.node gPool2p14_pool14Part0227
    gPool2p14_pool14Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0236 : BasePool := (.leaf ⟨((3315, -1530, 4590),
    (1530, -4947, -2754), (4590, 2754, -2397)), 0, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0237 : BasePool := (.leaf ⟨((3315, 4590, 1530), (-4590,
    2397, 2754), (1530, -2754, 4947)), 0, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0238 : BasePool := (.node gPool2p14_pool14Part0236
    gPool2p14_pool14Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0239 : BasePool := (.leaf ⟨((-5185, -2380, -1360),
    (2380, -2465, -4760), (1360, -4760, 3145)), 1, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0240 : BasePool := (.leaf ⟨((-5185, 1360, 2380), (-1360,
    3145, -4760), (-2380, -4760, -2465)), 4, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0241 : BasePool := (.node gPool2p14_pool14Part0239
    gPool2p14_pool14Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0242 : BasePool := (.node gPool2p14_pool14Part0238
    gPool2p14_pool14Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0243 : BasePool := (.leaf ⟨((-4947, 2754,
    1530), (-2754, -2397, -4590), (-1530, -4590, 3315)), 0, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0244 : BasePool := (.leaf ⟨((-3315, -1530,
    4590), (3978, -4029, 1530), (2754, 3978, 3315)), 0, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0245 : BasePool := (.node gPool2p14_pool14Part0243
    gPool2p14_pool14Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0246 : BasePool := (.leaf ⟨((3315, -2754,
    -3978), (-4590, -3315, -1530), (-1530, 3978, -4029)), 0, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0247 : BasePool := (.leaf ⟨((3145, 1360,
    4760), (-1360, -5185, 2380), (4760, -2380, -2465)), 2, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0248 : BasePool := (.node gPool2p14_pool14Part0246
    gPool2p14_pool14Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0249 : BasePool := (.node gPool2p14_pool14Part0245
    gPool2p14_pool14Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0250 : BasePool := (.node gPool2p14_pool14Part0242
    gPool2p14_pool14Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0251 : BasePool := (.node gPool2p14_pool14Part0235
    gPool2p14_pool14Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0252 : BasePool := (.node gPool2p14_pool14Part0220
    gPool2p14_pool14Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0253 : BasePool := (.node gPool2p14_pool14Part0189
    gPool2p14_pool14Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0254 : BasePool := (.node gPool2p14_pool14Part0126
    gPool2p14_pool14Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0255 : BasePool := (.leaf ⟨((4029, 3978, -1530), (-1530,
    3315, 4590), (3978, -2754,
    3315)), 0, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0256 : BasePool := (.leaf ⟨((2397, 2754, -4590), (-2754,
    4947, 1530), (4590, 1530, 3315)),
    0, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0257 : BasePool := (.node gPool2p14_pool14Part0255
    gPool2p14_pool14Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0258 : BasePool := (.leaf ⟨((2975, -3400, 3740), (-4760,
    -425, 3400), (-1700, -4760,
    -2975)), 1, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0259 : BasePool := (.leaf ⟨((-5661, 102, 1530), (-1530,
    -765, -5610), (102, -5814, 765)),
    0, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0260 : BasePool := (.node gPool2p14_pool14Part0258
    gPool2p14_pool14Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0261 : BasePool := (.node gPool2p14_pool14Part0257
    gPool2p14_pool14Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0262 : BasePool := (.leaf ⟨((765, 5814, 102), (-5610,
    765,
    -1530), (-1530, 102,
    5661)), 0, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0263 : BasePool := (.leaf ⟨((3565, 4646, 322), (4370,
    -3197,
    -2254), (-1610, 1610, -5405)),
    3, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0264 : BasePool := (.node gPool2p14_pool14Part0262
    gPool2p14_pool14Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0265 : BasePool := (.leaf ⟨((2975, 3740, 3400), (-1700,
    -2975, 4760), (4760, -3400, -425)),
    2, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0266 : BasePool := (.leaf ⟨((-5635, 1150, -1150), (-230,
    -4669, -3542), (-1610, -3358, 4531)), 3,
    5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0267 : BasePool := (.node gPool2p14_pool14Part0265
    gPool2p14_pool14Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0268 : BasePool := (.node gPool2p14_pool14Part0264
    gPool2p14_pool14Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0269 : BasePool := (.node gPool2p14_pool14Part0261
    gPool2p14_pool14Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0270 : BasePool := (.leaf ⟨((2093, 1426, -5290), (230,
    5635,
    1610), (5474,
    -782, 1955)), 3, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0271 : BasePool := (.leaf ⟨((3059, -2438, -4370), (-4738,
    -3059, -1610), (-1610,
    4370, -3565)), 4, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0272 : BasePool := (.node gPool2p14_pool14Part0270
    gPool2p14_pool14Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0273 : BasePool := (.leaf ⟨((2461, -598, -5290), (-5198,
    989, -2530), (1150,
    5750, -115)), 4, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0274 : BasePool := (.leaf ⟨((-4531, 3542, -1150), (3358,
    4669, 1150), (1610, 230,
    -5635)), 1, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0275 : BasePool := (.node gPool2p14_pool14Part0273
    gPool2p14_pool14Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0276 : BasePool := (.node gPool2p14_pool14Part0272
    gPool2p14_pool14Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0277 : BasePool := (.leaf ⟨((-1955, 3910, -3910), (1886,
    -3427, -4370),
    (-5198, -2714, -115)), 2, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0278 : BasePool := (.leaf ⟨((-1955, -3910, 3910), (3266,
    -4163, -2530),
    (4462, 1334, 3565)), 3, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0279 : BasePool := (.node gPool2p14_pool14Part0277
    gPool2p14_pool14Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0280 : BasePool := (.leaf ⟨((2093, 1426, 5290), (230,
    5635,
    -1610),
    (-5474, 782, 1955)), 4, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0281 : BasePool := (.leaf ⟨((-4515, -630, 3690), (3330,
    1965, 4410), (-1710,
    5490, -1155)), 0, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0282 : BasePool := (.node gPool2p14_pool14Part0280
    gPool2p14_pool14Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0283 : BasePool := (.node gPool2p14_pool14Part0279
    gPool2p14_pool14Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0284 : BasePool := (.node gPool2p14_pool14Part0276
    gPool2p14_pool14Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0285 : BasePool := (.node gPool2p14_pool14Part0269
    gPool2p14_pool14Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0286 : BasePool := (.leaf ⟨((-4515, 1710, 3330),
    (-3690, -1155, -4410), (-630, -5490, 1965)), 0, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0287 : BasePool := (.leaf ⟨((3553, -1496, 4420),
    (3400, -2975, -3740), (3196, 4828, -935)), 1, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0288 : BasePool := (.node gPool2p14_pool14Part0286
    gPool2p14_pool14Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0289 : BasePool := (.leaf ⟨((5715, -870, 990),
    (270, 5085, 2910), (-1290, -2790, 4995)), 0, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0290 : BasePool := (.leaf ⟨((1921, -2720, 4828), (-1360,
    -5185, -2380), (5372, -340, -2329)), 1, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0291 : BasePool := (.node gPool2p14_pool14Part0289
    gPool2p14_pool14Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0292 : BasePool := (.node gPool2p14_pool14Part0288
    gPool2p14_pool14Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0293 : BasePool := (.leaf ⟨((4505, 340, 3740),
    (1972, -5185, -1904), (3196, 2720, -4097)), 3, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0294 : BasePool := (.leaf ⟨((-4063, -2516, 3400), (340,
    4505, 3740), (-4216, 2788, -2975)), 4, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0295 : BasePool := (.node gPool2p14_pool14Part0293
    gPool2p14_pool14Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0296 : BasePool := (.leaf ⟨((4505, 3196, 1972), (3740,
    -4097, -1904), (340, 2720, -5185)), 4, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0297 : BasePool := (.leaf ⟨((5185, 1088, 2516), (1360,
    -5695,
    -340), (2380, 884, -5287)), 4, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0298 : BasePool := (.node gPool2p14_pool14Part0296
    gPool2p14_pool14Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0299 : BasePool := (.node gPool2p14_pool14Part0295
    gPool2p14_pool14Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0300 : BasePool := (.node gPool2p14_pool14Part0292
    gPool2p14_pool14Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0301 : BasePool := (.leaf ⟨((1485, -4410,
    3570), (-210, 3645, 4590), (-5670, -1290, 765)), 0, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0302 : BasePool := (.leaf ⟨((765, 5310, 2370),
    (-5610, 45, 1710), (1530, -2490, 5085)), 0, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0303 : BasePool := (.node gPool2p14_pool14Part0301
    gPool2p14_pool14Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0304 : BasePool := (.leaf ⟨((-3145, 4760, -1360),
    (-1768, 425, 5576), (4624, 3400, 1207)), 1, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0305 : BasePool := (.leaf ⟨((-765, 1530, -5610), (2370,
    -5085, -1710), (-5310, -2490, 45)), 0, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0306 : BasePool := (.node gPool2p14_pool14Part0304
    gPool2p14_pool14Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0307 : BasePool := (.node gPool2p14_pool14Part0303
    gPool2p14_pool14Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0308 : BasePool := (.leaf ⟨((3565, 4462, 1334),
    (3910, -1955, -3910), (-2530, 3266, -4163)), 2, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0309 : BasePool := (.leaf ⟨((5185, 1360, 2380), (1088,
    -5695, 884), (2516, -340, -5287)), 1, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0310 : BasePool := (.node gPool2p14_pool14Part0308
    gPool2p14_pool14Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0311 : BasePool := (.leaf ⟨((833, 5644, -1360), (-5780,
    935, 340), (544, 1292, 5695)), 3, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0312 : BasePool := (.leaf ⟨((-2431, -3740, -3808), (4420,
    935,
    -3740), (2992, -4420, 2431)), 3, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0313 : BasePool := (.node gPool2p14_pool14Part0311
    gPool2p14_pool14Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0314 : BasePool := (.node gPool2p14_pool14Part0310
    gPool2p14_pool14Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0315 : BasePool := (.node gPool2p14_pool14Part0307
    gPool2p14_pool14Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0316 : BasePool := (.node gPool2p14_pool14Part0300
    gPool2p14_pool14Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0317 : BasePool := (.node gPool2p14_pool14Part0285
    gPool2p14_pool14Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0318 : BasePool := (.leaf ⟨((-5185, -1904, -1972), (2720,
    -4097, -3196), (-340, -3740, 4505)), 3, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0319 : BasePool := (.leaf ⟨((-2975, -952, -4964), (-4760,
    2465, 2380), (1700, 5236, -2023)), 3, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0320 : BasePool := (.node gPool2p14_pool14Part0318
    gPool2p14_pool14Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0321 : BasePool := (.leaf ⟨((4777, -136, -3400), (-3400,
    -425, -4760), (-136, 5848, -425)), 4, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0322 : BasePool := (.leaf ⟨((2975, -1700, -4760), (-4964,
    -2023, -2380), (-952, 5236, -2465)), 4, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0323 : BasePool := (.node gPool2p14_pool14Part0321
    gPool2p14_pool14Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0324 : BasePool := (.node gPool2p14_pool14Part0320
    gPool2p14_pool14Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0325 : BasePool := (.leaf ⟨((45, -5610, 1710), (5310,
    765,
    2370), (-2490, 1530, 5085)), 0, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0326 : BasePool := (.leaf ⟨((-4515, 3690, -630), (-1710,
    -1155, 5490), (3330, 4410, 1965)), 0, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0327 : BasePool := (.node gPool2p14_pool14Part0325
    gPool2p14_pool14Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0328 : BasePool := (.leaf ⟨((-4515, 3330, -1710), (-630,
    1965, 5490), (3690, 4410, -1155)), 0, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0329 : BasePool := (.leaf ⟨((3315, 810, 4770), (4590,
    -2355,
    -2790), (1530, 5310, -1965)), 0, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0330 : BasePool := (.node gPool2p14_pool14Part0328
    gPool2p14_pool14Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0331 : BasePool := (.node gPool2p14_pool14Part0327
    gPool2p14_pool14Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0332 : BasePool := (.node gPool2p14_pool14Part0324
    gPool2p14_pool14Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0333 : BasePool := (.leaf ⟨((-3645, -4590, 210), (-1290,
    765, -5670), (4410, -3570, -1485)), 0, 0,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0334 : BasePool := (.leaf ⟨((-4275, -3990, -450), (3150,
    -2925, -3990), (2490, -3150, 4275)), 0, 0, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0335 : BasePool := (.node gPool2p14_pool14Part0333
    gPool2p14_pool14Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0336 : BasePool := (.leaf ⟨((3315, -3510, -3330), (4590,
    1005, 3510), (-1530, -4590, 3315)), 0, 0,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0337 : BasePool := (.leaf ⟨((-5015, -2720, -1360), (544,
    -3383, 4760), (-2992, 3944, 3145)), 2, 1, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0338 : BasePool := (.node gPool2p14_pool14Part0336
    gPool2p14_pool14Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0339 : BasePool := (.node gPool2p14_pool14Part0335
    gPool2p14_pool14Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0340 : BasePool := (.leaf ⟨((-2023, -2380, -4964), (5236,
    -2465, -952), (-1700, -4760,
    2975)), 2, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0341 : BasePool := (.leaf ⟨((4777, -3400, 136), (136,
    425,
    5848), (-3400, -4760, 425)), 3,
    2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0342 : BasePool := (.node gPool2p14_pool14Part0340
    gPool2p14_pool14Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0343 : BasePool := (.leaf ⟨((2465, 2380, 4760), (-2380,
    -4199, 3332), (4760, -3332, -799)), 3,
    6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0344 : BasePool := (.leaf ⟨((3145, 4760, -1360), (-3944,
    3383, 2720), (2992, -544, 5015)), 4, 1, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0345 : BasePool := (.node gPool2p14_pool14Part0343
    gPool2p14_pool14Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0346 : BasePool := (.node gPool2p14_pool14Part0342
    gPool2p14_pool14Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0347 : BasePool := (.node gPool2p14_pool14Part0339
    gPool2p14_pool14Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0348 : BasePool := (.node gPool2p14_pool14Part0332
    gPool2p14_pool14Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0349 : BasePool := (.leaf ⟨((-3145, 1360, -4760), (4624,
    -1207, -3400),
    (-1768, -5576, -425)), 4, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0350 : BasePool := (.leaf ⟨((-2835, -3570, -3690), (4230,
    765, -3990),
    (2910, -4590, 2205)), 0, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0351 : BasePool := (.node gPool2p14_pool14Part0349
    gPool2p14_pool14Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0352 : BasePool := (.leaf ⟨((-3315, 1530, -4590), (-3330,
    3315, 3510),
    (3510, 4590, -1005)), 0, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0353 : BasePool := (.leaf ⟨((-4515, -3690, -630), (1710,
    -1155, -5490),
    (3330, -4410, 1965)), 0, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0354 : BasePool := (.node gPool2p14_pool14Part0352
    gPool2p14_pool14Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0355 : BasePool := (.node gPool2p14_pool14Part0351
    gPool2p14_pool14Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0356 : BasePool := (.leaf ⟨((-1207, -1360, -5576), (4624,
    3145, -1768), (3400, -4760, 425)), 2, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0357 : BasePool := (.leaf ⟨((4097, 3196, -2720), (-3740,
    4505,
    -340), (1904, 1972, 5185)), 4, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0358 : BasePool := (.node gPool2p14_pool14Part0356
    gPool2p14_pool14Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0359 : BasePool := (.leaf ⟨((2835, 810, 5070), (210,
    -5805,
    810), (5130, -210, -2835)), 0, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0360 : BasePool := (.leaf ⟨((3645, 1290, 4410), (4590,
    -765,
    -3570),
    (-210, 5670, -1485)), 0, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0361 : BasePool := (.node gPool2p14_pool14Part0359
    gPool2p14_pool14Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0362 : BasePool := (.node gPool2p14_pool14Part0358
    gPool2p14_pool14Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0363 : BasePool := (.node gPool2p14_pool14Part0355
    gPool2p14_pool14Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0364 : BasePool := (.leaf ⟨((4125, -3510, -2250),
    (4050, 4125, 990), (990, -2250, 5325)), 0, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0365 : BasePool := (.leaf ⟨((-4275, 1950, -3510), (-3510,
    675, 4650), (1950, 5490, 675)), 0, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0366 : BasePool := (.node gPool2p14_pool14Part0364
    gPool2p14_pool14Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0367 : BasePool := (.leaf ⟨((3315, 4770, -810), (-1530,
    1965, 5310), (4590, -2790, 2355)), 0, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0368 : BasePool := (.leaf ⟨((-3295, -4840, -340), (-4760,
    3145,
    1360), (-940, 1040, -5695)), 1, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0369 : BasePool := (.node gPool2p14_pool14Part0367
    gPool2p14_pool14Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0370 : BasePool := (.node gPool2p14_pool14Part0366
    gPool2p14_pool14Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0371 : BasePool := (.leaf ⟨((-4735, -2980, 1760),
    (-2140, 4865, 2480), (-2720, 1360, -5015)), 1, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0372 : BasePool := (.leaf ⟨((-2615, 3040, -4280),
    (320, 4865, 3260), (5240, 1220, -2335)), 1, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0373 : BasePool := (.node gPool2p14_pool14Part0371
    gPool2p14_pool14Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0374 : BasePool := (.leaf ⟨((-1895, -4340, 3460),
    (-5540, 1255, -1460), (340, -3740, -4505)), 1, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0375 : BasePool := (.leaf ⟨((5215, 1240, -2380),
    (-2680, 2135, -4760), (-140, 5320, 2465)), 2, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0376 : BasePool := (.node gPool2p14_pool14Part0374
    gPool2p14_pool14Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0377 : BasePool := (.node gPool2p14_pool14Part0373
    gPool2p14_pool14Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0378 : BasePool := (.node gPool2p14_pool14Part0370
    gPool2p14_pool14Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0379 : BasePool := (.node gPool2p14_pool14Part0363
    gPool2p14_pool14Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0380 : BasePool := (.node gPool2p14_pool14Part0348
    gPool2p14_pool14Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0381 : BasePool := (.node gPool2p14_pool14Part0317
    gPool2p14_pool14Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0382 : BasePool := (.leaf ⟨((3815, 2420, -3740), (-3740,
    -935, -4420), (-2420, 5260, 935)), 2, 0,
    1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0383 : BasePool := (.leaf ⟨((-4865, -1220, -3040),
    (-3260,
    2335, 4280), (320, 5240, -2615)), 2, 0, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0384 : BasePool := (.node gPool2p14_pool14Part0382
    gPool2p14_pool14Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0385 : BasePool := (.leaf ⟨((4865, -1700, -2800), (1700,
    -2975, 4760), (-2800, -4760, -1975)), 3, 0,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0386 : BasePool := (.leaf ⟨((4225, 3740, -1600), (-740,
    2975, 5000), (4000, -3400, 2615)), 4, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0387 : BasePool := (.node gPool2p14_pool14Part0385
    gPool2p14_pool14Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0388 : BasePool := (.node gPool2p14_pool14Part0384
    gPool2p14_pool14Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0389 : BasePool := (.leaf ⟨((-2585, -2860, -4420),
    (-1820,
    -4135, 3740), (-4940, 3020, 935)), 4, 0,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0390 : BasePool := (.leaf ⟨((-5735, 1220, 140), (340,
    935,
    5780), (1180, 5660, -985)), 4, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0391 : BasePool := (.node gPool2p14_pool14Part0389
    gPool2p14_pool14Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0392 : BasePool := (.leaf ⟨((-5815, 760, -80), (520,
    4385,
    3860), (560, 3820, -4415)), 4, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0393 : BasePool := (.leaf ⟨((4385, 3820, 760), (3860,
    -4415,
    -80), (520, 560, -5815)), 4, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0394 : BasePool := (.node gPool2p14_pool14Part0392
    gPool2p14_pool14Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0395 : BasePool := (.node gPool2p14_pool14Part0391
    gPool2p14_pool14Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0396 : BasePool := (.node gPool2p14_pool14Part0388
    gPool2p14_pool14Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0397 : BasePool := (.leaf ⟨((-1437, 2034, -5310), (-3150,
    4275, 2490), (4734, 3462, 45)), 0, 1, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0398 : BasePool := (.leaf ⟨((-4515, 630, -3690), (3366,
    3213, -3570), (1638, -4866, -2835)), 0, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0399 : BasePool := (.node gPool2p14_pool14Part0397
    gPool2p14_pool14Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0400 : BasePool := (.leaf ⟨((-5085, -2166, 1962), (870,
    2637, 5166), (-2790, 4770, -1965)), 0, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0401 : BasePool := (.leaf ⟨((-1965, -630, -5490), (1530,
    -5661, 102), (-5310, -1398, 2061)), 0, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0402 : BasePool := (.node gPool2p14_pool14Part0400
    gPool2p14_pool14Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0403 : BasePool := (.node gPool2p14_pool14Part0399
    gPool2p14_pool14Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0404 : BasePool := (.leaf ⟨((-5325, 558, 2394), (990,
    5715,
    870), (-2250, 1194, -5283)), 0, 5, 8,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0405 : BasePool := (.leaf ⟨((-4125, 3906, 1458), (4050,
    3267, 2706), (990, 2910, -4995)), 0, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0406 : BasePool := (.node gPool2p14_pool14Part0404
    gPool2p14_pool14Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0407 : BasePool := (.leaf ⟨((5805, -774, 318), (810,
    5757,
    -774), (-210, 810, 5805)), 0, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0408 : BasePool := (.leaf ⟨((4515, -2574, 2718), (3330,
    4707, -1074), (-1710, 2370, 5085)), 0, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0409 : BasePool := (.node gPool2p14_pool14Part0407
    gPool2p14_pool14Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0410 : BasePool := (.node gPool2p14_pool14Part0406
    gPool2p14_pool14Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0411 : BasePool := (.node gPool2p14_pool14Part0403
    gPool2p14_pool14Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0412 : BasePool := (.node gPool2p14_pool14Part0396
    gPool2p14_pool14Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0413 : BasePool := (.leaf ⟨((3645, -3798, 2586), (4410,
    1965, -3330), (1290, 4014, 4077)),
    0, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0414 : BasePool := (.leaf ⟨((-1965, -3798, -4014), (4410,
    -3645, 1290), (-3330, -2586, 4077)), 0,
    5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0415 : BasePool := (.node gPool2p14_pool14Part0413
    gPool2p14_pool14Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0416 : BasePool := (.leaf ⟨((-5715, -558, 1194), (-990,
    5325, -2250), (-870, -2394, -5283)),
    0, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0417 : BasePool := (.leaf ⟨((-2835, -4866, 1638), (3570,
    -3213, -3366), (3690, -630, 4515)), 0, 6,
    13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0418 : BasePool := (.node gPool2p14_pool14Part0416
    gPool2p14_pool14Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0419 : BasePool := (.node gPool2p14_pool14Part0415
    gPool2p14_pool14Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0420 : BasePool := (.leaf ⟨((1005, -3510, 4590), (4590,
    3315, 1530), (-3510, 3330,
    3315)), 0, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0421 : BasePool := (.leaf ⟨((5085, 2790, 870), (-2910,
    4995,
    990), (-270, -1290, 5715)), 0,
    0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0422 : BasePool := (.node gPool2p14_pool14Part0420
    gPool2p14_pool14Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0423 : BasePool := (.leaf ⟨((3145, -4760, 1360), (-4840,
    -3295, -340), (1040, -940, -5695)),
    1, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0424 : BasePool := (.leaf ⟨((-4265, -1880, -3560),
    (-3640,
    -415, 4580), (-1720, 5540, -865)), 1, 0,
    6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0425 : BasePool := (.node gPool2p14_pool14Part0423
    gPool2p14_pool14Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0426 : BasePool := (.node gPool2p14_pool14Part0422
    gPool2p14_pool14Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0427 : BasePool := (.node gPool2p14_pool14Part0419
    gPool2p14_pool14Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0428 : BasePool := (.leaf ⟨((5015, 2720, -1360), (1760,
    -4735, -2980), (-2480,
    2140, -4865)), 1, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0429 : BasePool := (.leaf ⟨((-3895, -3160, -3040),
    (-3560,
    -95, 4660), (-2560, 4940,
    -1855)), 1, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0430 : BasePool := (.node gPool2p14_pool14Part0428
    gPool2p14_pool14Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0431 : BasePool := (.leaf ⟨((-2975, -4760, -1700), (4760,
    -1975, -2800), (1700,
    -2800, 4865)), 1, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0432 : BasePool := (.leaf ⟨((-4735, -2140, -2720),
    (-2980,
    4865, 1360), (1760, 2480,
    -5015)), 2, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0433 : BasePool := (.node gPool2p14_pool14Part0431
    gPool2p14_pool14Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0434 : BasePool := (.node gPool2p14_pool14Part0430
    gPool2p14_pool14Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0435 : BasePool := (.leaf ⟨((3425, 4760, 100), (-760,
    425,
    5800), (4700,
    -3400, 865)), 2, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0436 : BasePool := (.leaf ⟨((-2615, 3040, 4280), (320,
    4865,
    -3260), (-5240, -1220,
    -2335)), 2, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0437 : BasePool := (.node gPool2p14_pool14Part0435
    gPool2p14_pool14Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0438 : BasePool := (.leaf ⟨((2975, -3400, -3740), (5000,
    2615, 1600), (740,
    -4000, 4225)), 2, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0439 : BasePool := (.leaf ⟨((-3935, -3640, 2380), (280,
    -3415, -4760), (4340,
    -3080, 2465)), 3, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0440 : BasePool := (.node gPool2p14_pool14Part0438
    gPool2p14_pool14Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0441 : BasePool := (.node gPool2p14_pool14Part0437
    gPool2p14_pool14Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0442 : BasePool := (.node gPool2p14_pool14Part0434
    gPool2p14_pool14Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0443 : BasePool := (.node gPool2p14_pool14Part0427
    gPool2p14_pool14Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0444 : BasePool := (.node gPool2p14_pool14Part0412
    gPool2p14_pool14Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0445 : BasePool := (.leaf ⟨((-385, -1700,
    5600), (-4900, -2975, -1240), (3200, -4760, -1225)), 3, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0446 : BasePool := (.leaf ⟨((4385, 3820, -760),
    (3860, -4415, 80), (-520, -560, -5815)), 3, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0447 : BasePool := (.node gPool2p14_pool14Part0445
    gPool2p14_pool14Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0448 : BasePool := (.leaf ⟨((-5215, 1720, 2060),
    (-1160, 2615, -5120), (-2420, -4960, -1985)), 3, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0449 : BasePool := (.leaf ⟨((5735, -620, -1060),
    (-740, -5785, -620), (-980, 740, -5735)), 3, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0450 : BasePool := (.node gPool2p14_pool14Part0448
    gPool2p14_pool14Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0451 : BasePool := (.node gPool2p14_pool14Part0447
    gPool2p14_pool14Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0452 : BasePool := (.leaf ⟨((2665, 2240,
    4720), (-5120, 65, 2860), (1040, -5420, 1985)), 3, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0453 : BasePool := (.leaf ⟨((2585, 220, -5260),
    (-940, 5785, -220), (5180, 940, 2585)), 3, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0454 : BasePool := (.node gPool2p14_pool14Part0452
    gPool2p14_pool14Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0455 : BasePool := (.leaf ⟨((4415, 2380, 3040),
    (-2740, 5185, -80), (-2720, -1360, 5015)), 4, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0456 : BasePool := (.leaf ⟨((3145, -1360, 4760), (-3440,
    3455, 3260), (-3560, -4540, 1055)), 4, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0457 : BasePool := (.node gPool2p14_pool14Part0455
    gPool2p14_pool14Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0458 : BasePool := (.node gPool2p14_pool14Part0454
    gPool2p14_pool14Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0459 : BasePool := (.node gPool2p14_pool14Part0451
    gPool2p14_pool14Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0460 : BasePool := (.leaf ⟨((5225,
    -1760, -2000), (-1760, 1025, -5500), (2000, 5500, 385)), 4, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0461 : BasePool := (.leaf ⟨((723, 5814,
    270), (5670, -765, 1290), (1314, 102, -5715)), 0, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0462 : BasePool := (.node gPool2p14_pool14Part0460
    gPool2p14_pool14Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0463 : BasePool := (.leaf ⟨((4707, -1074,
    -3330), (2370, 5085, 1710), (2574, -2718, 4515)), 0, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0464 : BasePool := (.leaf ⟨((2349, 1782, 5070),
    (-4518, 3651, 810), (-2910, -4230, 2835)), 0, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0465 : BasePool := (.node gPool2p14_pool14Part0463
    gPool2p14_pool14Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0466 : BasePool := (.node gPool2p14_pool14Part0462
    gPool2p14_pool14Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0467 : BasePool := (.leaf ⟨((3411,
    4770, -102), (-4590, 3315, 1530), (1302, -810, 5661)), 0, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0468 : BasePool := (.leaf ⟨((-1485, -4410,
    3570), (4662, 1155, 3366), (-3234, 3690, 3213)), 0, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0469 : BasePool := (.node gPool2p14_pool14Part0467
    gPool2p14_pool14Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0470 : BasePool := (.leaf ⟨((2637, 870,
    5166), (-2166, -5085, 1962), (4770, -2790, -1965)), 0, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0471 : BasePool := (.leaf ⟨((4419, 1458,
    3570), (-3042, -2019, 4590), (2370, -5310, -765)), 0, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0472 : BasePool := (.node gPool2p14_pool14Part0470
    gPool2p14_pool14Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0473 : BasePool := (.node gPool2p14_pool14Part0469
    gPool2p14_pool14Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0474 : BasePool := (.node gPool2p14_pool14Part0466
    gPool2p14_pool14Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0475 : BasePool := (.node gPool2p14_pool14Part0459
    gPool2p14_pool14Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0476 : BasePool := (.leaf ⟨((2205, 978, -5346), (-2910,
    5085, -270), (4590, 2754, 2397)), 0, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0477 : BasePool := (.leaf ⟨((-4125, 1638, 3834), (3510,
    4275, 1950), (-2250, 3666, -3987)), 0, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0478 : BasePool := (.node gPool2p14_pool14Part0476
    gPool2p14_pool14Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0479 : BasePool := (.leaf ⟨((-5715, -870, 990), (870,
    819,
    5742), (-990, 5742, -669)), 0, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0480 : BasePool := (.leaf ⟨((-675, 5826, 18), (1950, 243,
    -5526), (-5490, -630, -1965)), 0, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0481 : BasePool := (.node gPool2p14_pool14Part0479
    gPool2p14_pool14Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0482 : BasePool := (.node gPool2p14_pool14Part0478
    gPool2p14_pool14Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0483 : BasePool := (.leaf ⟨((2835, -2910, 4230), (5070,
    2349, -1782), (-810, 4518, 3651)), 0, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0484 : BasePool := (.leaf ⟨((-2205, 4590, -2910), (-3990,
    765, 4230), (3690, 3570, 2835)), 0, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0485 : BasePool := (.node gPool2p14_pool14Part0483
    gPool2p14_pool14Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0486 : BasePool := (.leaf ⟨((4995, 2910, 990), (-2790,
    5085,
    -870), (-1290, 270, 5715)), 0, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0487 : BasePool := (.leaf ⟨((3815,
    3740, 2420), (2420, 935, -5260), (-3740, 4420, -935)), 1, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0488 : BasePool := (.node gPool2p14_pool14Part0486
    gPool2p14_pool14Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0489 : BasePool := (.node gPool2p14_pool14Part0485
    gPool2p14_pool14Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0490 : BasePool := (.node gPool2p14_pool14Part0482
    gPool2p14_pool14Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0491 : BasePool := (.leaf ⟨((5215, 2380, 1240), (140,
    2465,
    -5320), (-2680, 4760, 2135)), 1, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0492 : BasePool := (.leaf ⟨((-3935, 2380, 3640), (4340,
    2465, 3080), (-280, 4760, -3415)), 1, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0493 : BasePool := (.node gPool2p14_pool14Part0491
    gPool2p14_pool14Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0494 : BasePool := (.leaf ⟨((-1375, -5260, -2200),
    (-2740,
    -1375, 5000), (-5000, 2200, -2135)), 1, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0495 : BasePool := (.leaf ⟨((-4735, 3440, 380), (80,
    -535,
    5840), (3460, 4720, 385)), 1, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0496 : BasePool := (.node gPool2p14_pool14Part0494
    gPool2p14_pool14Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0497 : BasePool := (.node gPool2p14_pool14Part0493
    gPool2p14_pool14Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0498 : BasePool := (.leaf ⟨((2465, 4340, 3080), (2380,
    -3935, 3640), (4760, -280, -3415)), 1, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0499 : BasePool := (.leaf ⟨((2135, -5320, 1240), (-4760,
    -2465, -2380), (2680, -140, -5215)), 2, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0500 : BasePool := (.node gPool2p14_pool14Part0498
    gPool2p14_pool14Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0501 : BasePool := (.leaf ⟨((935, 3740, 4420), (-3020,
    4135,
    -2860), (-4940, -1820, 2585)), 2, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0502 : BasePool := (.leaf ⟨((-4895, 1540, 2840), (-3140,
    -1055, -4840), (-760, -5560, 1705)), 2, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0503 : BasePool := (.node gPool2p14_pool14Part0501
    gPool2p14_pool14Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0504 : BasePool := (.node gPool2p14_pool14Part0500
    gPool2p14_pool14Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0505 : BasePool := (.node gPool2p14_pool14Part0497
    gPool2p14_pool14Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0506 : BasePool := (.node gPool2p14_pool14Part0490
    gPool2p14_pool14Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0507 : BasePool := (.node gPool2p14_pool14Part0475
    gPool2p14_pool14Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0508 : BasePool := (.node gPool2p14_pool14Part0444
    gPool2p14_pool14Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0509 : BasePool := (.node gPool2p14_pool14Part0381
    gPool2p14_pool14Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p14_pool14Part0510 : BasePool := (.node gPool2p14_pool14Part0254
    gPool2p14_pool14Part0509)

/-- Generated certificate root. -/
noncomputable def pool14 : BasePool := gPool2p14_pool14Part0510

theorem pool14_ok : poolValid 17 23 dirs17 dirs23 pool14 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
