/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p5 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool5` for the quad geo pool2p5 case. -/
noncomputable abbrev gPool2p5_pool5_part_0000 : BasePool := (.leaf ⟨((2355, -2538, 4734), (2790,
    4995, 1290), (-4590, 1734, 3213)), 0, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0001 : BasePool := (.leaf ⟨((-3545, 340, 4660), (4652,
    -289,
    3560), (436, 5848, -95)), 1, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0002 : BasePool := (.node gPool2p5_pool5_part_0000
    gPool2p5_pool5_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0003 : BasePool := (.leaf ⟨((-5209, 1988, 1820), (1540,
    -1055,
    5560), (2212, 5416, 415)), 1, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0004 : BasePool := (.leaf ⟨((3647, 4496, -940), (-1504,
    2303,
    5180),
    (4340, -2980, 2585)), 1, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0005 : BasePool := (.node gPool2p5_pool5_part_0003
    gPool2p5_pool5_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0006 : BasePool := (.node gPool2p5_pool5_part_0002
    gPool2p5_pool5_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0007 : BasePool := (.leaf ⟨((4169, -208, -4120), (2000,
    5225,
    1760), (3608, -2656, 3785)), 1, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0008 : BasePool := (.leaf ⟨((4385, -3880, -340), (-872,
    -479,
    -5780),
    (3796, 4372, -935)), 1, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0009 : BasePool := (.node gPool2p5_pool5_part_0007
    gPool2p5_pool5_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0010 : BasePool := (.leaf ⟨((-5719, 392, -1240), (520,
    5815,
    -560),
    (1192, -656, -5705)), 1, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0011 : BasePool := (.leaf ⟨((3127, -2936, 4000), (136,
    4777,
    3400), (-4960,
    -1720, 2615)), 1, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0012 : BasePool := (.node gPool2p5_pool5_part_0010
    gPool2p5_pool5_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0013 : BasePool := (.node gPool2p5_pool5_part_0009
    gPool2p5_pool5_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0014 : BasePool := (.node gPool2p5_pool5_part_0006
    gPool2p5_pool5_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0015 : BasePool := (.leaf ⟨((3425, 4700, -760), (3748,
    -3239,
    -3140), (-2936, 1348, -4895)), 1, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0016 : BasePool := (.leaf ⟨((3967, -4256, -740), (-4144,
    -4033,
    980), (-1220, -140, -5735)), 1, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0017 : BasePool := (.node gPool2p5_pool5_part_0015
    gPool2p5_pool5_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0018 : BasePool := (.leaf ⟨((5185, -1580, -2240), (-1972,
    -5479, -700), (-1904, 1372, -5375)), 1, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0019 : BasePool := (.leaf ⟨((2215, 796, -5372), (4540,
    -3455,
    1360), (-2980, -4672, -1921)), 1, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0020 : BasePool := (.node gPool2p5_pool5_part_0018
    gPool2p5_pool5_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0021 : BasePool := (.node gPool2p5_pool5_part_0017
    gPool2p5_pool5_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0022 : BasePool := (.leaf ⟨((5815, 136, -752), (760,
    -425, 5800), (80, -5848, -439)), 1, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0023 : BasePool := (.leaf ⟨((-3785, -2720, -3560), (-1760,
    -3383,
    4456), (-4120, 3944, 1367)), 1, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0024 : BasePool := (.node gPool2p5_pool5_part_0022
    gPool2p5_pool5_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0025 : BasePool := (.leaf ⟨((2335, -4328, 3196), (-4120,
    -3679, -1972), (3460, -1460, -4505)), 1, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0026 : BasePool := (.leaf ⟨((4135, -4100, 700), (700, -287,
    -5816), (4100, 4184, 287)), 1, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0027 : BasePool := (.node gPool2p5_pool5_part_0025
    gPool2p5_pool5_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0028 : BasePool := (.node gPool2p5_pool5_part_0024
    gPool2p5_pool5_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0029 : BasePool := (.node gPool2p5_pool5_part_0021
    gPool2p5_pool5_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0030 : BasePool := (.node gPool2p5_pool5_part_0014
    gPool2p5_pool5_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0031 : BasePool := (.leaf ⟨((-5735,
    -140, -1220), (980, -4033, -4144), (-740, -4256, 3967)), 1, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0032 : BasePool := (.leaf ⟨((-1865, -80,
    5560), (4400, -3607, 1424), (3400, 4624, 1207)), 1, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0033 : BasePool := (.node gPool2p5_pool5_part_0031
    gPool2p5_pool5_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0034 : BasePool := (.leaf ⟨((-4135, -1900,
    -3700), (3700, 703, -4496), (1900, -5504, 703)), 1, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0035 : BasePool := (.leaf ⟨((-5185, -1972, 1904),
    (-980, -2471, -5228), (2560, -4940, 1855)), 1, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0036 : BasePool := (.node gPool2p5_pool5_part_0034
    gPool2p5_pool5_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0037 : BasePool := (.node gPool2p5_pool5_part_0033
    gPool2p5_pool5_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0038 : BasePool := (.leaf ⟨((4385,
    -760, -3820), (3400, 3553, 3196), (1900, -4604, 3097)), 1, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0039 : BasePool := (.leaf ⟨((2945, -2128,
    4604), (-3040, 3521, 3572), (-4060, -4180, 665)), 1, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0040 : BasePool := (.node gPool2p5_pool5_part_0038
    gPool2p5_pool5_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0041 : BasePool := (.leaf ⟨((535, 5680,
    -1360), (5072, -1129, -2720), (-2896, -928, -5015)), 2, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0042 : BasePool := (.leaf ⟨((-935, 4420,
    3740), (-5092, -2431, 1600), (2756, -2992, 4225)), 2, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0043 : BasePool := (.node gPool2p5_pool5_part_0041
    gPool2p5_pool5_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0044 : BasePool := (.node gPool2p5_pool5_part_0040
    gPool2p5_pool5_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0045 : BasePool := (.node gPool2p5_pool5_part_0037
    gPool2p5_pool5_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0046 : BasePool := (.leaf ⟨((-4583, -3644, -340), (-3356,
    3967, 2720), (-1460, 2320, -5185)), 2, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0047 : BasePool := (.leaf ⟨((5785, -620, 740), (-52, 4289,
    4000), (-964, -3952, 4225)), 2, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0048 : BasePool := (.node gPool2p5_pool5_part_0046
    gPool2p5_pool5_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0049 : BasePool := (.leaf ⟨((-4993, -2524, -1760), (-3076,
    4007, 2980), (-80, 3460, -4735)), 2, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0050 : BasePool := (.leaf ⟨((-5209, 1988, -1820), (1540,
    -1055, -5560), (-2212, -5416, 415)), 2, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0051 : BasePool := (.node gPool2p5_pool5_part_0049
    gPool2p5_pool5_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0052 : BasePool := (.node gPool2p5_pool5_part_0048
    gPool2p5_pool5_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0053 : BasePool := (.leaf ⟨((-4001, -2168, -3700), (4280,
    -2335, -3260), (-268, -4924, 3175)), 2, 1, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0054 : BasePool := (.leaf ⟨((-5185, 2720, 340), (-2608,
    -5119,
    1180), (844, 892, 5735)), 2, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0055 : BasePool := (.node gPool2p5_pool5_part_0053
    gPool2p5_pool5_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0056 : BasePool := (.leaf ⟨((4825, 1900, -2740), (2188,
    -5441,
    80), (-2516, -1088, -5185)), 2, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0057 : BasePool := (.leaf ⟨((-4447, -1396, -3560), (2804,
    -4903, -1580), (-2600, -2900, 4385)), 2, 1, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0058 : BasePool := (.node gPool2p5_pool5_part_0056
    gPool2p5_pool5_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0059 : BasePool := (.node gPool2p5_pool5_part_0055
    gPool2p5_pool5_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0060 : BasePool := (.node gPool2p5_pool5_part_0052
    gPool2p5_pool5_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0061 : BasePool := (.node gPool2p5_pool5_part_0045
    gPool2p5_pool5_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0062 : BasePool := (.node gPool2p5_pool5_part_0030
    gPool2p5_pool5_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0063 : BasePool := (.leaf ⟨((4441, -2012, 3260), (380,
    -4735,
    -3440),
    (3812, 2816, -3455)), 2, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0064 : BasePool := (.leaf ⟨((5159, -100, 2788), (-2212,
    3425,
    4216), (-1700,
    -4760, 2975)), 2, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0065 : BasePool := (.node gPool2p5_pool5_part_0063
    gPool2p5_pool5_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0066 : BasePool := (.leaf ⟨((3241, -4760, 1112), (4888,
    3145,
    -784), (40,
    1360, 5705)), 2, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0067 : BasePool := (.leaf ⟨((-5119, 2720, 892), (2608,
    5185,
    -844), (-1180, -340,
    -5735)), 2, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0068 : BasePool := (.node gPool2p5_pool5_part_0066
    gPool2p5_pool5_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0069 : BasePool := (.node gPool2p5_pool5_part_0065
    gPool2p5_pool5_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0070 : BasePool := (.leaf ⟨((-3041, 520, 4988), (-3512,
    -4385,
    -1684),
    (3580, -3860, 2585)), 2, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0071 : BasePool := (.leaf ⟨((5281, -2420, -808), (1292,
    935,
    5644), (-2200,
    -5260, 1375)), 2, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0072 : BasePool := (.node gPool2p5_pool5_part_0070
    gPool2p5_pool5_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0073 : BasePool := (.leaf ⟨((4441, -3260, 2012), (3812,
    3455,
    -2816), (380,
    3440, 4735)), 2, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0074 : BasePool := (.leaf ⟨((2359, -3200, -4312), (3712,
    4375,
    -1216), (3880, -2240,
    3785)), 2, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0075 : BasePool := (.node gPool2p5_pool5_part_0073
    gPool2p5_pool5_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0076 : BasePool := (.node gPool2p5_pool5_part_0072
    gPool2p5_pool5_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0077 : BasePool := (.node gPool2p5_pool5_part_0069
    gPool2p5_pool5_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0078 : BasePool := (.leaf ⟨((2849, -4180, 2968), (4268,
    3815,
    1276), (-2840, 1540, 4895)), 2, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0079 : BasePool := (.leaf ⟨((-5287, -2380, -884), (-2060,
    5215,
    -1720), (1484, -1240, -5537)), 2, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0080 : BasePool := (.node gPool2p5_pool5_part_0078
    gPool2p5_pool5_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0081 : BasePool := (.leaf ⟨((5735, -1180, 340), (-892,
    -5119, -2720), (844, 2608, -5185)), 2, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0082 : BasePool := (.leaf ⟨((-4711, -3052, -1700), (-2900,
    1825,
    4760), (-1948, 4664, -2975)), 2, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0083 : BasePool := (.node gPool2p5_pool5_part_0081
    gPool2p5_pool5_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0084 : BasePool := (.node gPool2p5_pool5_part_0080
    gPool2p5_pool5_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0085 : BasePool := (.leaf ⟨((1727, -5236, -2000),
    (-236, 2023, -5500), (5600, 1700, 385)), 2, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0086 : BasePool := (.leaf ⟨((5081, 2492, 1540), (-1540,
    4895, -2840), (-2492, 2056, 4895)), 2, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0087 : BasePool := (.node gPool2p5_pool5_part_0085
    gPool2p5_pool5_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0088 : BasePool := (.leaf ⟨((-4249, 2732, 2980), (2380,
    5185, -1360), (-3268, 224, -4865)), 2, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0089 : BasePool := (.leaf ⟨((-665, 5620, -1540), (-908,
    -1631,
    -5560), (-5756, -392, 1055)), 2, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0090 : BasePool := (.node gPool2p5_pool5_part_0088
    gPool2p5_pool5_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0091 : BasePool := (.node gPool2p5_pool5_part_0087
    gPool2p5_pool5_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0092 : BasePool := (.node gPool2p5_pool5_part_0084
    gPool2p5_pool5_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0093 : BasePool := (.node gPool2p5_pool5_part_0077
    gPool2p5_pool5_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0094 : BasePool := (.leaf ⟨((-4327,
    3836, -980), (3164, 4223, 2560), (2380, 1360, -5185)), 2, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0095 : BasePool := (.leaf ⟨((4505, -340,
    -3740), (-908, 5569, -1600), (3644, 1808, 4225)), 2, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0096 : BasePool := (.node gPool2p5_pool5_part_0094
    gPool2p5_pool5_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0097 : BasePool := (.leaf ⟨((4825, 700,
    3260), (1052, -5761, -320), (3164, 848, -4865)), 2, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0098 : BasePool := (.leaf ⟨((-2905, -4660, -2060),
    (-5068, 2399, 1720), (-524, 2632, -5215)), 2, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0099 : BasePool := (.node gPool2p5_pool5_part_0097
    gPool2p5_pool5_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0100 : BasePool := (.node gPool2p5_pool5_part_0096
    gPool2p5_pool5_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0101 : BasePool := (.leaf ⟨((5225,
    2000, -1760), (-208, 4169, 4120), (2656, -3608, 3785)), 2, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0102 : BasePool := (.leaf ⟨((-2945, 1060,
    -4960), (-4868, -2201, 2420), (-1424, 5332, 1985)), 2, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0103 : BasePool := (.node gPool2p5_pool5_part_0101
    gPool2p5_pool5_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0104 : BasePool := (.leaf ⟨((-3937,
    4316, 520), (-3484, -2713, -3860), (-2600, -2900, 4385)), 2, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0105 : BasePool := (.leaf ⟨((1535, -3196,
    4672), (5660, 935, -1220), (-80, 4828, 3329)), 2, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0106 : BasePool := (.node gPool2p5_pool5_part_0104
    gPool2p5_pool5_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0107 : BasePool := (.node gPool2p5_pool5_part_0103
    gPool2p5_pool5_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0108 : BasePool := (.node gPool2p5_pool5_part_0100
    gPool2p5_pool5_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0109 : BasePool := (.leaf ⟨((3815, -1276, -4268), (-1540,
    4895, -2840), (4180, 2968, 2849)), 2, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0110 : BasePool := (.leaf ⟨((-1535, 4480, -3460), (-5360,
    -2303, -604), (-1820, 3004, 4697)), 2, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0111 : BasePool := (.node gPool2p5_pool5_part_0109
    gPool2p5_pool5_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0112 : BasePool := (.leaf ⟨((-4385, -2732, -2776), (3820,
    -2201, -3868), (760, -4700, 3425)), 2, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0113 : BasePool := (.leaf ⟨((-5225, 208, -2656), (-2000,
    -4169, 3608), (-1760, 4120, 3785)), 2, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0114 : BasePool := (.node gPool2p5_pool5_part_0112
    gPool2p5_pool5_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0115 : BasePool := (.node gPool2p5_pool5_part_0111
    gPool2p5_pool5_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0116 : BasePool := (.leaf ⟨((-2335, 2168, 4924), (-4280,
    -4001, -268), (3260, -3700, 3175)), 2, 5,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0117 : BasePool := (.leaf ⟨((4825, 2188, 2516), (1900,
    -5441,
    1088), (2740, -80, -5185)), 2, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0118 : BasePool := (.node gPool2p5_pool5_part_0116
    gPool2p5_pool5_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0119 : BasePool := (.leaf ⟨((4825, 1396, -3028), (2740,
    1375,
    5000), (1900, -5528, 479)), 2, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0120 : BasePool := (.leaf ⟨((5695, -128, -1396), (-1360,
    -1921, -5372), (-340, 5540, -1895)), 2, 6, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0121 : BasePool := (.node gPool2p5_pool5_part_0119
    gPool2p5_pool5_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0122 : BasePool := (.node gPool2p5_pool5_part_0118
    gPool2p5_pool5_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0123 : BasePool := (.node gPool2p5_pool5_part_0115
    gPool2p5_pool5_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0124 : BasePool := (.node gPool2p5_pool5_part_0108
    gPool2p5_pool5_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0125 : BasePool := (.node gPool2p5_pool5_part_0093
    gPool2p5_pool5_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0126 : BasePool := (.node gPool2p5_pool5_part_0062
    gPool2p5_pool5_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0127 : BasePool := (.leaf ⟨((-5185, 980, 2560), (2380,
    4327,
    3164), (-1360, 3836, -4223)), 2, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0128 : BasePool := (.leaf ⟨((-5273, -2380, 964), (-140,
    2465,
    5320),
    (-2564, 4760, -2273)), 3, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0129 : BasePool := (.node gPool2p5_pool5_part_0127
    gPool2p5_pool5_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0130 : BasePool := (.leaf ⟨((-703, -2420, -5296), (5780,
    -935,
    -340), (-704, -5260, 2497)), 3, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0131 : BasePool := (.leaf ⟨((-2585, 4940, -1820), (364,
    -1855,
    -5552), (-5252, -2560, 511)), 3, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0132 : BasePool := (.node gPool2p5_pool5_part_0130
    gPool2p5_pool5_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0133 : BasePool := (.node gPool2p5_pool5_part_0129
    gPool2p5_pool5_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0134 : BasePool := (.leaf ⟨((2111, -4748, 2720),
    (-5420, -2215, 340), (752, -2636, -5185)), 3, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0135 : BasePool := (.leaf ⟨((-3785, 3560, -2720), (4120,
    1367, -3944), (-1760, -4456, -3383)), 3, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0136 : BasePool := (.node gPool2p5_pool5_part_0134
    gPool2p5_pool5_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0137 : BasePool := (.leaf ⟨((-5185, 2380, -1360),
    (1580, 217, -5644), (-2240, -5356, -833)), 3, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0138 : BasePool := (.leaf ⟨((3935, 280, 4340), (-280,
    5857, -124), (-4340, -124, 3943)), 3, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0139 : BasePool := (.node gPool2p5_pool5_part_0137
    gPool2p5_pool5_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0140 : BasePool := (.node gPool2p5_pool5_part_0136
    gPool2p5_pool5_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0141 : BasePool := (.node gPool2p5_pool5_part_0133
    gPool2p5_pool5_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0142 : BasePool := (.leaf ⟨((-2905,
    5068, 524), (-4660, -2399, -2632), (-2060, -1720, 5215)), 3, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0143 : BasePool := (.leaf ⟨((3295, 3668,
    -3176), (-940, 4249, 3932), (4760, -1700, 2975)), 3, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0144 : BasePool := (.node gPool2p5_pool5_part_0142
    gPool2p5_pool5_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0145 : BasePool := (.leaf ⟨((3175, 1004,
    4828), (2740, 4415, -2720), (-4100, 3728, 1921)), 3, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0146 : BasePool := (.leaf ⟨((4735, -892, -3344),
    (-2980, 1831, -4708), (1760, 5500, 1025)), 3, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0147 : BasePool := (.node gPool2p5_pool5_part_0145
    gPool2p5_pool5_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0148 : BasePool := (.node gPool2p5_pool5_part_0144
    gPool2p5_pool5_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0149 : BasePool := (.leaf ⟨((-5185,
    1972, 1904), (980, -2471, 5228), (2560, 4940, 1855)), 3, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0150 : BasePool := (.leaf ⟨((4735, -2980,
    -1760), (3460, 4007, 2524), (-80, -3076, 4993)), 3, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0151 : BasePool := (.node gPool2p5_pool5_part_0149
    gPool2p5_pool5_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0152 : BasePool := (.leaf ⟨((4225, 3740,
    -1600), (2756, -935, 5092), (2992, -4420, -2431)), 4, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0153 : BasePool := (.leaf ⟨((4121, 2380, -3428),
    (4172, -2465, 3304), (-100, -4760, -3425)), 4, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0154 : BasePool := (.node gPool2p5_pool5_part_0152
    gPool2p5_pool5_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0155 : BasePool := (.node gPool2p5_pool5_part_0151
    gPool2p5_pool5_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0156 : BasePool := (.node gPool2p5_pool5_part_0148
    gPool2p5_pool5_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0157 : BasePool := (.node gPool2p5_pool5_part_0141
    gPool2p5_pool5_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0158 : BasePool := (.leaf ⟨((-5185, 340, -2720), (2636,
    2215,
    -4748), (752, -5420, -2111)), 4, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0159 : BasePool := (.leaf ⟨((-2791, -1220, -5012), (-2212,
    -4865, 2416), (-4660, 3040, 1855)), 4, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0160 : BasePool := (.node gPool2p5_pool5_part_0158
    gPool2p5_pool5_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0161 : BasePool := (.leaf ⟨((4543, 2000, -3124), (3200,
    385,
    4900), (1876, -5500, -793)), 4, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0162 : BasePool := (.leaf ⟨((-4097, 4100, 896), (-3740,
    -4135,
    1820), (1904, 700, 5503)), 4, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0163 : BasePool := (.node gPool2p5_pool5_part_0161
    gPool2p5_pool5_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0164 : BasePool := (.node gPool2p5_pool5_part_0160
    gPool2p5_pool5_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0165 : BasePool := (.leaf ⟨((4225, -1600, 3740), (-2992,
    2431,
    4420), (-2756, -5092, 935)), 4, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0166 : BasePool := (.leaf ⟨((4063, 2516, -3400), (1684,
    -5287,
    -1900), (-3880, 340, -4385)), 4, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0167 : BasePool := (.node gPool2p5_pool5_part_0165
    gPool2p5_pool5_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0168 : BasePool := (.leaf ⟨((-2431, 3808, -3740), (560,
    -3905,
    -4340), (-5308, -2156, 1255)), 4, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0169 : BasePool := (.leaf ⟨((-4993, 2524, -1760), (3076,
    4007,
    -2980), (-80, -3460, -4735)), 4, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0170 : BasePool := (.node gPool2p5_pool5_part_0168
    gPool2p5_pool5_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0171 : BasePool := (.node gPool2p5_pool5_part_0167
    gPool2p5_pool5_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0172 : BasePool := (.node gPool2p5_pool5_part_0164
    gPool2p5_pool5_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0173 : BasePool := (.leaf ⟨((-4199, 3332, -2380), (-4060,
    -2945, 3040), (532, 3824, 4415)),
    4, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0174 : BasePool := (.leaf ⟨((-5225, 2000, 1760), (2608,
    4631,
    2480), (-544, 2992, -5015)), 4, 4,
    12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0175 : BasePool := (.node gPool2p5_pool5_part_0173
    gPool2p5_pool5_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0176 : BasePool := (.leaf ⟨((-2615, 320, 5240), (-5248,
    -311,
    -2600), (136, -5848, 425)), 4, 4,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0177 : BasePool := (.leaf ⟨((3175, -3700, 3260), (-268,
    -4001,
    -4280), (4924, 2168, -2335)), 4, 4, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0178 : BasePool := (.node gPool2p5_pool5_part_0176
    gPool2p5_pool5_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0179 : BasePool := (.node gPool2p5_pool5_part_0175
    gPool2p5_pool5_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0180 : BasePool := (.leaf ⟨((5287, 1484, 2060), (884,
    -5537,
    1720), (2380, -1240, -5215)),
    4, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0181 : BasePool := (.leaf ⟨((-2905, -1148, -4964), (-3460,
    4639, 952), (3740, 3400, -2975)), 4, 5,
    4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0182 : BasePool := (.node gPool2p5_pool5_part_0180
    gPool2p5_pool5_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0183 : BasePool := (.leaf ⟨((5815, 80, -760), (-80, -5737,
    -1216), (-760, 1216, -5687)), 4, 5, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0184 : BasePool := (.leaf ⟨((4865, -848, -3164), (-320,
    -5761,
    1052), (-3260, -700, -4825)), 4, 5, 6,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0185 : BasePool := (.node gPool2p5_pool5_part_0183
    gPool2p5_pool5_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0186 : BasePool := (.node gPool2p5_pool5_part_0182
    gPool2p5_pool5_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0187 : BasePool := (.node gPool2p5_pool5_part_0179
    gPool2p5_pool5_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0188 : BasePool := (.node gPool2p5_pool5_part_0172
    gPool2p5_pool5_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0189 : BasePool := (.node gPool2p5_pool5_part_0157
    gPool2p5_pool5_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0190 : BasePool := (.leaf ⟨((-2585, -3580, 3860), (220,
    4223,
    4064),
    (-5260, 1936, -1727)), 4, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0191 : BasePool := (.leaf ⟨((4895, 1276, 2968), (1540,
    3815,
    -4180), (-2840,
    4268, 2849)), 4, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0192 : BasePool := (.node gPool2p5_pool5_part_0190
    gPool2p5_pool5_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0193 : BasePool := (.leaf ⟨((-5215, -2420, -1160), (140,
    -2777, 5164),
    (-2680, 4564, 2527)), 4, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0194 : BasePool := (.leaf ⟨((-5735, -1132, 476), (-980,
    2849,
    -5032), (740,
    -5000, -2975)), 4, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0195 : BasePool := (.node gPool2p5_pool5_part_0193
    gPool2p5_pool5_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0196 : BasePool := (.node gPool2p5_pool5_part_0192
    gPool2p5_pool5_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0197 : BasePool := (.leaf ⟨((-5065, -1160, -2720), (1160,
    4183,
    -3944), (2720, -3944, -3383)), 4, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0198 : BasePool := (.leaf ⟨((5215, 2228, 1496), (2380,
    -2329,
    -4828), (-1240, 4900, -2975)), 4, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0199 : BasePool := (.node gPool2p5_pool5_part_0197
    gPool2p5_pool5_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0200 : BasePool := (.leaf ⟨((2945, 2128, -4604), (3040,
    3521, 3572), (4060, -4180, 665)), 4, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0201 : BasePool := (.leaf ⟨((-3145, -3944, 2992), (-4840,
    1705,
    -2840), (1040, -3992, -4169)), 4, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0202 : BasePool := (.node gPool2p5_pool5_part_0200
    gPool2p5_pool5_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0203 : BasePool := (.node gPool2p5_pool5_part_0199
    gPool2p5_pool5_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0204 : BasePool := (.node gPool2p5_pool5_part_0196
    gPool2p5_pool5_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0205 : BasePool := (.leaf ⟨((3455, 1636,
    -4448), (3260, 3175, 3700), (3440, -4652, 961)), 4, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0206 : BasePool := (.leaf ⟨((3895, -4384, -88),
    (-3040, -2615, -4280), (3160, 2888, -4009)), 4, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0207 : BasePool := (.node gPool2p5_pool5_part_0205
    gPool2p5_pool5_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0208 : BasePool := (.leaf ⟨((4505, -2516,
    2788), (-2060, 1985, 5120), (-3140, -4912, 641)), 4, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0209 : BasePool := (.leaf ⟨((-4865, -3268, 224),
    (-2980, 4249, -2732), (1360, -2380, -5185)), 4, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0210 : BasePool := (.node gPool2p5_pool5_part_0208
    gPool2p5_pool5_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0211 : BasePool := (.node gPool2p5_pool5_part_0207
    gPool2p5_pool5_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0212 : BasePool := (.leaf ⟨((-3105,
    2760, -4140), (2760, -3105, -4140), (-4140, -4140, 345)), 0, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0213 : BasePool := (.leaf ⟨((5175, 2760,
    0), (2760, -5175, 0), (0, 0, -5865)), 0, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0214 : BasePool := (.node gPool2p5_pool5_part_0212
    gPool2p5_pool5_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0215 : BasePool := (.leaf ⟨((1955, 5474, 782), (-3910,
    1955, -3910), (-3910, 782, 4301)), 1, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0216 : BasePool := (.leaf ⟨((5175, 0, -2760), (0, -5865,
    0),
    (-2760, 0, -5175)), 0, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0217 : BasePool := (.node gPool2p5_pool5_part_0215
    gPool2p5_pool5_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0218 : BasePool := (.node gPool2p5_pool5_part_0214
    gPool2p5_pool5_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0219 : BasePool := (.node gPool2p5_pool5_part_0211
    gPool2p5_pool5_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0220 : BasePool := (.node gPool2p5_pool5_part_0204
    gPool2p5_pool5_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0221 : BasePool := (.leaf ⟨((345, -4140, -4140),
    (-4140, -3105, 2760), (-4140, 2760, -3105)), 0, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0222 : BasePool := (.leaf ⟨((115, 5290, -2530), (-3910,
    1955, 3910), (4370, 1610, 3565)), 2, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0223 : BasePool := (.node gPool2p5_pool5_part_0221
    gPool2p5_pool5_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0224 : BasePool := (.leaf ⟨((-3565, 4370, -1610), (-2530,
    -115, 5290), (3910, 3910, 1955)), 2, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0225 : BasePool := (.leaf ⟨((-3315, 1530, 4590), (4590,
    -765,
    3570), (1530, 5610, -765)), 0, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0226 : BasePool := (.node gPool2p5_pool5_part_0224
    gPool2p5_pool5_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0227 : BasePool := (.node gPool2p5_pool5_part_0223
    gPool2p5_pool5_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0228 : BasePool := (.leaf ⟨((-3315, -1530, 4590),
    (-4590, -765, -3570), (1530, -5610, -765)), 0, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0229 : BasePool := (.leaf ⟨((-4131, -2142, 3570),
    (3570, 765, 4590), (-2142, 5406, 765)), 0, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0230 : BasePool := (.node gPool2p5_pool5_part_0228
    gPool2p5_pool5_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0231 : BasePool := (.leaf ⟨((-765, -4590, 3570),
    (-1530, -3315, -4590), (5610, -1530, -765)), 0, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0232 : BasePool := (.leaf ⟨((-765, -3570, -4590),
    (-5610, -765, 1530), (-1530, 4590, -3315)), 0, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0233 : BasePool := (.node gPool2p5_pool5_part_0231
    gPool2p5_pool5_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0234 : BasePool := (.node gPool2p5_pool5_part_0230
    gPool2p5_pool5_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0235 : BasePool := (.node gPool2p5_pool5_part_0227
    gPool2p5_pool5_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0236 : BasePool := (.leaf ⟨((5695, 340, -1360), (340, 5185,
    2720), (1360, -2720, 5015)), 2, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0237 : BasePool := (.leaf ⟨((765,
    -5814, 102), (5610, 765, 1530), (-1530, -102, 5661)), 0, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0238 : BasePool := (.node gPool2p5_pool5_part_0236
    gPool2p5_pool5_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0239 : BasePool := (.leaf ⟨((1449,
    4968, 2760), (-2760, 3105, -4140), (-4968, -276, 3105)), 0, 4, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0240 : BasePool := (.leaf ⟨((-3315, -1530,
    -4590), (3978, -4029, -1530), (-2754, -3978, 3315)), 0, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0241 : BasePool := (.node gPool2p5_pool5_part_0239
    gPool2p5_pool5_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0242 : BasePool := (.node gPool2p5_pool5_part_0238
    gPool2p5_pool5_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0243 : BasePool := (.leaf ⟨((935, 4420, -3740), (5780,
    -935,
    340), (-340, -3740, -4505)), 4, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0244 : BasePool := (.leaf ⟨((115,
    1150, 5750), (-1150, -5635, 1150), (5750, -1150, 115)), 2, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0245 : BasePool := (.node gPool2p5_pool5_part_0243
    gPool2p5_pool5_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0246 : BasePool := (.leaf ⟨((-345,
    -828, 5796), (-4140, -4071, -828), (4140, -4140, -345)), 0, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0247 : BasePool := (.leaf ⟨((-5635, 782,
    1426), (-1610, -1955, -5290), (-230, -5474, 2093)), 2, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0248 : BasePool := (.node gPool2p5_pool5_part_0246
    gPool2p5_pool5_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0249 : BasePool := (.node gPool2p5_pool5_part_0245
    gPool2p5_pool5_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0250 : BasePool := (.node gPool2p5_pool5_part_0242
    gPool2p5_pool5_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0251 : BasePool := (.node gPool2p5_pool5_part_0235
    gPool2p5_pool5_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0252 : BasePool := (.node gPool2p5_pool5_part_0220
    gPool2p5_pool5_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0253 : BasePool := (.node gPool2p5_pool5_part_0189
    gPool2p5_pool5_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0254 : BasePool := (.node gPool2p5_pool5_part_0126
    gPool2p5_pool5_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0255 : BasePool := (.leaf ⟨((765, -4590, -3570), (3570,
    3213,
    -3366), (4590, -1734,
    3213)), 0, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0256 : BasePool := (.leaf ⟨((-5405, -322, 2254), (-1610,
    -3565, -4370), (1610, -4646,
    3197)), 3, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0257 : BasePool := (.node gPool2p5_pool5_part_0255
    gPool2p5_pool5_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0258 : BasePool := (.leaf ⟨((5405, -1610, -1610), (1610,
    5635,
    -230), (1610, -230,
    5635)), 4, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0259 : BasePool := (.leaf ⟨((3519, -2208, -4140), (0, 5175,
    -2760), (4692, 1656, 3105)), 0,
    1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0260 : BasePool := (.node gPool2p5_pool5_part_0258
    gPool2p5_pool5_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0261 : BasePool := (.node gPool2p5_pool5_part_0257
    gPool2p5_pool5_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0262 : BasePool := (.leaf ⟨((3105, -4968, -276), (2760,
    1449,
    4968), (-4140, -2760,
    3105)), 0, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0263 : BasePool := (.leaf ⟨((765, -4590, 3570), (3570,
    3213,
    3366), (-4590, 1734, 3213)), 0,
    6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0264 : BasePool := (.node gPool2p5_pool5_part_0262
    gPool2p5_pool5_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0265 : BasePool := (.leaf ⟨((3427, -2714, 3910), (4370,
    -115,
    -3910), (1886, 5198, 1955)), 1,
    1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0266 : BasePool := (.leaf ⟨((-2975, 1700, -4760), (-3740,
    2975, 3400), (3400, 4760, -425)), 3, 0, 0,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0267 : BasePool := (.node gPool2p5_pool5_part_0265
    gPool2p5_pool5_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0268 : BasePool := (.node gPool2p5_pool5_part_0264
    gPool2p5_pool5_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0269 : BasePool := (.node gPool2p5_pool5_part_0261
    gPool2p5_pool5_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0270 : BasePool := (.leaf ⟨((-4071, 828, 4140), (4140,
    -345,
    4140), (828, 5796,
    -345)), 0, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0271 : BasePool := (.leaf ⟨((935, -4420, -3740), (-5780,
    -935,
    -340), (-340, 3740, -4505)),
    2, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0272 : BasePool := (.node gPool2p5_pool5_part_0270
    gPool2p5_pool5_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0273 : BasePool := (.leaf ⟨((1449, -4968, -2760), (2760,
    3105,
    -4140), (4968, -276, 3105)),
    0, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0274 : BasePool := (.leaf ⟨((3105, -4140, 2760), (4692,
    3519,
    0), (-1656, 2208, 5175)), 0, 4, 10,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0275 : BasePool := (.node gPool2p5_pool5_part_0273
    gPool2p5_pool5_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0276 : BasePool := (.node gPool2p5_pool5_part_0272
    gPool2p5_pool5_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0277 : BasePool := (.leaf ⟨((2397, -4590, 2754), (4590,
    3315,
    1530), (-2754, 1530, 4947)), 0,
    3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0278 : BasePool := (.leaf ⟨((-5661, -102, 1530), (1530,
    -765,
    5610), (102, 5814, 765)), 0, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0279 : BasePool := (.node gPool2p5_pool5_part_0277
    gPool2p5_pool5_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0280 : BasePool := (.leaf ⟨((765, 4230, -3990), (-3570,
    -2835,
    -3690), (-4590, 2910, 2205)), 0, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0281 : BasePool := (.leaf ⟨((-115, 5290, 2530), (-1150,
    2461,
    -5198), (-5750, -598, 989)), 4, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0282 : BasePool := (.node gPool2p5_pool5_part_0280
    gPool2p5_pool5_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0283 : BasePool := (.node gPool2p5_pool5_part_0279
    gPool2p5_pool5_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0284 : BasePool := (.node gPool2p5_pool5_part_0276
    gPool2p5_pool5_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0285 : BasePool := (.node gPool2p5_pool5_part_0269
    gPool2p5_pool5_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0286 : BasePool := (.leaf ⟨((115, -1150, 5750), (1150,
    -5635,
    -1150), (5750, 1150,
    115)), 4, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0287 : BasePool := (.leaf ⟨((-765, 4590, 3570), (-5406,
    765,
    -2142), (-2142, -3570, 4131)),
    0, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0288 : BasePool := (.node gPool2p5_pool5_part_0286
    gPool2p5_pool5_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0289 : BasePool := (.leaf ⟨((1005, -4590, -3510), (3510,
    3315,
    -3330), (4590, -1530, 3315)),
    0, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0290 : BasePool := (.leaf ⟨((-5085, -1710, -2370), (-2490,
    45,
    5310), (-1530, 5610, -765)), 0, 0, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0291 : BasePool := (.node gPool2p5_pool5_part_0289
    gPool2p5_pool5_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0292 : BasePool := (.node gPool2p5_pool5_part_0288
    gPool2p5_pool5_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0293 : BasePool := (.leaf ⟨((765, -1290, -5670), (-4590,
    -3645, 210), (-3570, 4410, -1485)),
    0, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0294 : BasePool := (.leaf ⟨((-115, -4370, -3910), (-5750,
    851,
    -782), (1150, 3818, -4301)), 3, 5,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0295 : BasePool := (.node gPool2p5_pool5_part_0293
    gPool2p5_pool5_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0296 : BasePool := (.leaf ⟨((-115, -5198, -2714), (-3910,
    -1955, 3910), (-4370, 1886, -3427)), 4,
    5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0297 : BasePool := (.leaf ⟨((-5015, 544, -2992), (2720,
    3383,
    -3944), (1360, -4760, -3145)), 2, 6, 0,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0298 : BasePool := (.node gPool2p5_pool5_part_0296
    gPool2p5_pool5_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0299 : BasePool := (.node gPool2p5_pool5_part_0295
    gPool2p5_pool5_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0300 : BasePool := (.node gPool2p5_pool5_part_0292
    gPool2p5_pool5_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0301 : BasePool := (.leaf ⟨((1965, 630, -5490), (-3330,
    -4515,
    -1710), (-4410, 3690,
    -1155)), 0, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0302 : BasePool := (.leaf ⟨((2835, -4230, 2910), (-3570,
    765,
    4590), (-3690, -3990,
    -2205)), 0, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0303 : BasePool := (.node gPool2p5_pool5_part_0301
    gPool2p5_pool5_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0304 : BasePool := (.leaf ⟨((1965, 3330, 4410), (-630,
    -4515,
    3690), (5490, -1710,
    -1155)), 0, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0305 : BasePool := (.leaf ⟨((-1955, 5474, -782), (1610,
    1357,
    5474), (5290, 1610,
    -1955)), 3, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0306 : BasePool := (.node gPool2p5_pool5_part_0304
    gPool2p5_pool5_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0307 : BasePool := (.node gPool2p5_pool5_part_0303
    gPool2p5_pool5_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0308 : BasePool := (.leaf ⟨((425, -5848, -136), (4760, 425,
    -3400), (3400,
    136, 4777)), 1, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0309 : BasePool := (.leaf ⟨((-935, 5644, 1292), (5780, 833,
    544), (340, 1360, -5695)),
    2, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0310 : BasePool := (.node gPool2p5_pool5_part_0308
    gPool2p5_pool5_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0311 : BasePool := (.leaf ⟨((935, -5780, 340), (5644, 833,
    -1360), (1292, 544, 5695)), 4,
    4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0312 : BasePool := (.leaf ⟨((865, -4700, -3400), (-100,
    3425,
    -4760), (5800, 760, 425)), 2, 0, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0313 : BasePool := (.node gPool2p5_pool5_part_0311
    gPool2p5_pool5_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0314 : BasePool := (.node gPool2p5_pool5_part_0310
    gPool2p5_pool5_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0315 : BasePool := (.node gPool2p5_pool5_part_0307
    gPool2p5_pool5_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0316 : BasePool := (.node gPool2p5_pool5_part_0300
    gPool2p5_pool5_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0317 : BasePool := (.node gPool2p5_pool5_part_0285
    gPool2p5_pool5_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0318 : BasePool := (.leaf ⟨((3455, -3440, 3260), (-1360,
    3145,
    4760),
    (-4540, -3560, 1055)), 3, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0319 : BasePool := (.leaf ⟨((4135, -700, 4100), (1900,
    -4825,
    -2740), (3700,
    3260, -3175)), 4, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0320 : BasePool := (.node gPool2p5_pool5_part_0318
    gPool2p5_pool5_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0321 : BasePool := (.leaf ⟨((1705, 2840, -4840), (-760,
    -4895,
    -3140),
    (-5560, 1540, -1055)), 4, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0322 : BasePool := (.leaf ⟨((-5695, -1040, 940), (-1360,
    3145,
    -4760),
    (340, -4840, -3295)), 4, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0323 : BasePool := (.node gPool2p5_pool5_part_0321
    gPool2p5_pool5_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0324 : BasePool := (.node gPool2p5_pool5_part_0320
    gPool2p5_pool5_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0325 : BasePool := (.leaf ⟨((675, -5490, -1950), (5598,
    1155, -1314), (1614, -1710, 5373)), 0, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0326 : BasePool := (.leaf ⟨((-5085, 2370, 1710), (2910,
    3789,
    3402), (270, 3798, -4461)), 0, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0327 : BasePool := (.node gPool2p5_pool5_part_0325
    gPool2p5_pool5_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0328 : BasePool := (.leaf ⟨((-4125, 3834, -1638), (2250,
    3987,
    3666), (3510, 1950, -4275)), 0, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0329 : BasePool := (.leaf ⟨((45, -5610, -1710), (5310, 765,
    -2370),
    (2490, -1530, 5085)), 0, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0330 : BasePool := (.node gPool2p5_pool5_part_0328
    gPool2p5_pool5_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0331 : BasePool := (.node gPool2p5_pool5_part_0327
    gPool2p5_pool5_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0332 : BasePool := (.node gPool2p5_pool5_part_0324
    gPool2p5_pool5_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0333 : BasePool := (.leaf ⟨((4125, -4050, 990),
    (3510, 4125, 2250), (-2250, -990, 5325)), 0, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0334 : BasePool := (.leaf ⟨((-1155, -1710, -5490), (3690,
    -4515, 630), (-4410, -3330, 1965)), 0, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0335 : BasePool := (.node gPool2p5_pool5_part_0333
    gPool2p5_pool5_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0336 : BasePool := (.leaf ⟨((4505, -340, -3740), (2516,
    -4063, 3400), (-2788, -4216, -2975)), 2, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0337 : BasePool := (.leaf ⟨((2329, -5372, -340), (4828,
    1921,
    2720), (-2380, -1360, 5185)), 2, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0338 : BasePool := (.node gPool2p5_pool5_part_0336
    gPool2p5_pool5_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0339 : BasePool := (.node gPool2p5_pool5_part_0335
    gPool2p5_pool5_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0340 : BasePool := (.leaf ⟨((2465, -4760, 2380),
    (-4760, -799, 3332), (-2380, -3332, -4199)), 4, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0341 : BasePool := (.leaf ⟨((-535, -1360, -5680),
    (2320, 5185, -1460), (5360, -2380, 65)), 1, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0342 : BasePool := (.node gPool2p5_pool5_part_0340
    gPool2p5_pool5_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0343 : BasePool := (.leaf ⟨((-1055, 4540, -3560),
    (3260, 3455, 3440), (4760, -1360, -3145)), 1, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0344 : BasePool := (.leaf ⟨((-3295, 4760, 940), (-4840,
    -3145, -1040), (-340, -1360, 5695)), 2, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0345 : BasePool := (.node gPool2p5_pool5_part_0343
    gPool2p5_pool5_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0346 : BasePool := (.node gPool2p5_pool5_part_0342
    gPool2p5_pool5_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0347 : BasePool := (.node gPool2p5_pool5_part_0339
    gPool2p5_pool5_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0348 : BasePool := (.node gPool2p5_pool5_part_0332
    gPool2p5_pool5_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0349 : BasePool := (.leaf ⟨((425, -3400, -4760), (-2600,
    -4385, 2900), (-5240, 1900, -1825)), 2, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0350 : BasePool := (.leaf ⟨((2465, 3080, -4340), (4760,
    -3415,
    280), (-2380, -3640, -3935)), 2, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0351 : BasePool := (.node gPool2p5_pool5_part_0349
    gPool2p5_pool5_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0352 : BasePool := (.leaf ⟨((-935, 5780, 340), (2140, 665,
    -5420), (-5380, -740, -2215)), 3, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0353 : BasePool := (.leaf ⟨((-2615, -4960, 1720), (-5120,
    1985, -2060), (1160, -2420, -5215)), 3, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0354 : BasePool := (.node gPool2p5_pool5_part_0352
    gPool2p5_pool5_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0355 : BasePool := (.node gPool2p5_pool5_part_0351
    gPool2p5_pool5_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0356 : BasePool := (.leaf ⟨((425, 760, -5800), (-4760,
    3425,
    100), (3400, 4700, 865)), 3, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0357 : BasePool := (.leaf ⟨((5215, -1240, -2380), (2680,
    2135,
    4760), (-140, -5320, 2465)), 4, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0358 : BasePool := (.node gPool2p5_pool5_part_0356
    gPool2p5_pool5_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0359 : BasePool := (.leaf ⟨((5705, -560, 1240), (560,
    -3905,
    -4340), (1240, 4340, -3745)), 4, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0360 : BasePool := (.leaf ⟨((865, -5800, -100), (-3400,
    -425,
    -4760), (4700, 760, -3425)), 4, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0361 : BasePool := (.node gPool2p5_pool5_part_0359
    gPool2p5_pool5_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0362 : BasePool := (.node gPool2p5_pool5_part_0358
    gPool2p5_pool5_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0363 : BasePool := (.node gPool2p5_pool5_part_0355
    gPool2p5_pool5_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0364 : BasePool := (.leaf ⟨((4825, -2740, -1900), (-3260,
    -3175, -3700), (700, 4100, -4135)), 4, 0,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0365 : BasePool := (.leaf ⟨((-5015, -3040, 80), (-2720,
    4415,
    -2740), (1360, -2380, -5185)), 4, 0, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0366 : BasePool := (.node gPool2p5_pool5_part_0364
    gPool2p5_pool5_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0367 : BasePool := (.leaf ⟨((675, 4650, 3510), (4854,
    -2403,
    2250), (3222, 2646, -4125)), 0, 1, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0368 : BasePool := (.leaf ⟨((4275, -3150, -2490), (2754,
    4947,
    -1530), (2922, -54, 5085)), 0, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0369 : BasePool := (.node gPool2p5_pool5_part_0367
    gPool2p5_pool5_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0370 : BasePool := (.node gPool2p5_pool5_part_0366
    gPool2p5_pool5_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0371 : BasePool := (.leaf ⟨((-675, -3510, -4650), (-5562,
    -1005, 1566), (-1734, 4590, -3213)), 0,
    3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0372 : BasePool := (.leaf ⟨((-45, 5310, -2490), (-1998,
    -2355,
    -4986), (-5514, 810, 1827)), 0, 3, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0373 : BasePool := (.node gPool2p5_pool5_part_0371
    gPool2p5_pool5_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0374 : BasePool := (.leaf ⟨((-5085, -2370, 1710), (1074,
    -4707, -3330), (2718, -2574, 4515)), 0, 4,
    5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0375 : BasePool := (.leaf ⟨((-5325, 2394, -558), (2250,
    5283,
    1194), (990, 870, -5715)), 0, 5, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0376 : BasePool := (.node gPool2p5_pool5_part_0374
    gPool2p5_pool5_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0377 : BasePool := (.node gPool2p5_pool5_part_0373
    gPool2p5_pool5_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0378 : BasePool := (.node gPool2p5_pool5_part_0370
    gPool2p5_pool5_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0379 : BasePool := (.node gPool2p5_pool5_part_0363
    gPool2p5_pool5_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0380 : BasePool := (.node gPool2p5_pool5_part_0348
    gPool2p5_pool5_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0381 : BasePool := (.node gPool2p5_pool5_part_0317
    gPool2p5_pool5_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0382 : BasePool := (.leaf ⟨((765, 5610, 1530), (-1290,
    -1341, 5562), (5670, -1062, 1059)), 0, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0383 : BasePool := (.leaf ⟨((-4125, -3834, 1638), (-2250,
    3987,
    3666), (-3510, 1950, -4275)), 0, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0384 : BasePool := (.node gPool2p5_pool5_part_0382
    gPool2p5_pool5_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0385 : BasePool := (.leaf ⟨((765, -2142, 5406), (5310,
    -1965,
    -1530), (2370, 5094, 1683)), 0, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0386 : BasePool := (.leaf ⟨((4275, 2034, -3462), (3150,
    1437,
    4734),
    (2490, -5310, -45)), 0, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0387 : BasePool := (.node gPool2p5_pool5_part_0385
    gPool2p5_pool5_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0388 : BasePool := (.node gPool2p5_pool5_part_0384
    gPool2p5_pool5_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0389 : BasePool := (.leaf ⟨((-2585, 2980, -4340), (-548,
    -4961, -3080), (-5236, -952, 2465)), 1, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0390 : BasePool := (.leaf ⟨((935, -5380, -2140), (-4828,
    -1921, 2720), (-3196, 1328, -4735)), 1, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0391 : BasePool := (.node gPool2p5_pool5_part_0389
    gPool2p5_pool5_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0392 : BasePool := (.leaf ⟨((2615, -5248, -136),
    (-320, -311, 5848), (-5240, -2600, -425)), 1, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0393 : BasePool := (.leaf ⟨((-1985, -5420, -1040), (2060,
    -1753, 5204), (-5120, 1396, 2497)), 1, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0394 : BasePool := (.node gPool2p5_pool5_part_0392
    gPool2p5_pool5_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0395 : BasePool := (.node gPool2p5_pool5_part_0391
    gPool2p5_pool5_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0396 : BasePool := (.node gPool2p5_pool5_part_0388
    gPool2p5_pool5_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0397 : BasePool := (.leaf ⟨((5185, 340,
    -2720), (2740, -473, 5164), (80, -5836, -577)), 1, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0398 : BasePool := (.leaf ⟨((857, -1276, -5660),
    (-1724, 5407, -1480), (5540, 1880, 415)), 2, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0399 : BasePool := (.node gPool2p5_pool5_part_0397
    gPool2p5_pool5_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0400 : BasePool := (.leaf ⟨((65, -4576, -3668),
    (5360, 1535, -1820), (2380, -3332, 4199)), 2, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0401 : BasePool := (.leaf ⟨((1865, 4400, 3400), (5360,
    -2377, 136), (1480, 3064, -4777)), 2, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0402 : BasePool := (.node gPool2p5_pool5_part_0400
    gPool2p5_pool5_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0403 : BasePool := (.node gPool2p5_pool5_part_0399
    gPool2p5_pool5_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0404 : BasePool := (.leaf ⟨((-4415, 3860, -80),
    (-1844, -2215, -5108), (-3392, -3820, 2881)), 3, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0405 : BasePool := (.leaf ⟨((1025, 5500, 1760),
    (-1892, -1369, 5380), (5456, -1508, 1535)), 3, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0406 : BasePool := (.node gPool2p5_pool5_part_0404
    gPool2p5_pool5_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0407 : BasePool := (.leaf ⟨((-2431, 3808, 3740),
    (560, -3905, 4340), (5308, 2156, 1255)), 3, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0408 : BasePool := (.leaf ⟨((-1535, 3332, 4576), (1820,
    -4199, 3668), (5360, 2380, 65)), 3, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0409 : BasePool := (.node gPool2p5_pool5_part_0407
    gPool2p5_pool5_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0410 : BasePool := (.node gPool2p5_pool5_part_0406
    gPool2p5_pool5_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0411 : BasePool := (.node gPool2p5_pool5_part_0403
    gPool2p5_pool5_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0412 : BasePool := (.node gPool2p5_pool5_part_0396
    gPool2p5_pool5_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0413 : BasePool := (.leaf ⟨((-4825,
    -1052, 3164), (-700, 5761, 848), (-3260, 320, -4865)), 3, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0414 : BasePool := (.leaf ⟨((415, -4792,
    -3356), (1480, -3169, 4708), (-5660, -1180, 985)), 3, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0415 : BasePool := (.node gPool2p5_pool5_part_0413
    gPool2p5_pool5_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0416 : BasePool := (.leaf ⟨((-2465,
    4760, -2380), (-1624, 1825, 5332), (5068, 2900, 551)), 4, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0417 : BasePool := (.leaf ⟨((4351, 80, 3932),
    (-2368, 4735, 2524), (-3140, -3460, 3545)), 4, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0418 : BasePool := (.node gPool2p5_pool5_part_0416
    gPool2p5_pool5_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0419 : BasePool := (.node gPool2p5_pool5_part_0415
    gPool2p5_pool5_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0420 : BasePool := (.leaf ⟨((-287, -700,
    5816), (4100, 4135, 700), (-4184, 4100, 287)), 4, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0421 : BasePool := (.leaf ⟨((665, 4180, 4060),
    (3572, -3521, 3040), (4604, 2128, -2945)), 4, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0422 : BasePool := (.node gPool2p5_pool5_part_0420
    gPool2p5_pool5_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0423 : BasePool := (.leaf ⟨((-2335, 5176,
    1468), (-5240, -1825, -1900), (-1220, -2068, 5351)), 4, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0424 : BasePool := (.leaf ⟨((-3785, 536,
    4448), (3560, 3895, 2560), (-2720, 4352, -2839)), 4, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0425 : BasePool := (.node gPool2p5_pool5_part_0423
    gPool2p5_pool5_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0426 : BasePool := (.node gPool2p5_pool5_part_0422
    gPool2p5_pool5_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0427 : BasePool := (.node gPool2p5_pool5_part_0419
    gPool2p5_pool5_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0428 : BasePool := (.leaf ⟨((385, 2000, -5500), (3200,
    4543,
    1876), (4900, -3124, -793)), 4, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0429 : BasePool := (.leaf ⟨((1955, 3910, 3910), (782,
    -4301,
    3910), (5474, -782, -1955)), 4, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0430 : BasePool := (.node gPool2p5_pool5_part_0428
    gPool2p5_pool5_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0431 : BasePool := (.leaf ⟨((-3105, -2760, -4140), (-2760,
    -3105, 4140), (-4140, 4140, 345)), 0, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0432 : BasePool := (.leaf ⟨((5635, -230, -1610), (-230,
    5635,
    -1610), (1610, 1610, 5405)), 1, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0433 : BasePool := (.node gPool2p5_pool5_part_0431
    gPool2p5_pool5_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0434 : BasePool := (.node gPool2p5_pool5_part_0430
    gPool2p5_pool5_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0435 : BasePool := (.leaf ⟨((-3315, 4590, -1530), (1530,
    -765,
    -5610), (-4590, -3570, -765)), 0, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0436 : BasePool := (.leaf ⟨((-3565, -1610, 4370), (3910,
    1955,
    3910), (-2530, 5290, -115)), 3, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0437 : BasePool := (.node gPool2p5_pool5_part_0435
    gPool2p5_pool5_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0438 : BasePool := (.leaf ⟨((5865, 0, 0), (0, 897, -5796),
    (0,
    5796, 897)), 0, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0439 : BasePool := (.leaf ⟨((115, -5750,
    1150), (-5750, 115, 1150), (-1150, -1150, -5635)), 1, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0440 : BasePool := (.node gPool2p5_pool5_part_0438
    gPool2p5_pool5_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0441 : BasePool := (.node gPool2p5_pool5_part_0437
    gPool2p5_pool5_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0442 : BasePool := (.node gPool2p5_pool5_part_0434
    gPool2p5_pool5_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0443 : BasePool := (.node gPool2p5_pool5_part_0427
    gPool2p5_pool5_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0444 : BasePool := (.node gPool2p5_pool5_part_0412
    gPool2p5_pool5_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0445 : BasePool := (.leaf ⟨((4029, 1530, 3978), (-3978,
    3315,
    2754), (-1530, -4590, 3315)), 0, 3,
    0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0446 : BasePool := (.leaf ⟨((-2465, -4760, 2380), (-4760,
    3145, 1360), (-2380, -1360, -5185)), 1, 0, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0447 : BasePool := (.node gPool2p5_pool5_part_0445
    gPool2p5_pool5_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0448 : BasePool := (.leaf ⟨((3315, 4590, -1530), (-4590,
    2397,
    -2754), (-1530, 2754, 4947)), 0, 5, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0449 : BasePool := (.leaf ⟨((-2355, 810, 5310), (-4590,
    -3315,
    -1530), (2790, -4770, 1965)), 0, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0450 : BasePool := (.node gPool2p5_pool5_part_0448
    gPool2p5_pool5_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0451 : BasePool := (.node gPool2p5_pool5_part_0447
    gPool2p5_pool5_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0452 : BasePool := (.leaf ⟨((-425, 3400, 4760), (136, 4777,
    -3400), (-5848, -136, -425)), 2, 4, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0453 : BasePool := (.leaf ⟨((5325, 2250, -990), (-990,
    4125,
    4050), (2250, -3510, 4125)), 0, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0454 : BasePool := (.node gPool2p5_pool5_part_0452
    gPool2p5_pool5_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0455 : BasePool := (.leaf ⟨((-935, -3740, -4420), (-4828,
    2975, -1496), (3196, 3400, -3553)), 2, 3, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0456 : BasePool := (.leaf ⟨((-2431, -3740, 3808), (4420,
    935,
    3740), (-2992, 4420, 2431)), 4, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0457 : BasePool := (.node gPool2p5_pool5_part_0455
    gPool2p5_pool5_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0458 : BasePool := (.node gPool2p5_pool5_part_0454
    gPool2p5_pool5_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0459 : BasePool := (.node gPool2p5_pool5_part_0451
    gPool2p5_pool5_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0460 : BasePool := (.leaf ⟨((2975, 4216, 2788), (3400,
    -4063,
    2516), (3740, 340, -4505)), 4,
    5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0461 : BasePool := (.leaf ⟨((3785, -40, 4480), (4120, 2335,
    -3460), (-1760, 5380, 1535)), 2, 0, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0462 : BasePool := (.node gPool2p5_pool5_part_0460
    gPool2p5_pool5_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0463 : BasePool := (.leaf ⟨((3565, 4462, -1334), (3910,
    -1955,
    3910), (2530, -3266, -4163)), 1, 5,
    6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0464 : BasePool := (.leaf ⟨((-5695, 1088, 884), (1360,
    5185,
    2380), (-340, 2516, -5287)), 1, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0465 : BasePool := (.node gPool2p5_pool5_part_0463
    gPool2p5_pool5_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0466 : BasePool := (.node gPool2p5_pool5_part_0462
    gPool2p5_pool5_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0467 : BasePool := (.leaf ⟨((5287, -2516, -340), (2380,
    5185,
    -1360), (884, 1088, 5695)), 2, 4, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0468 : BasePool := (.leaf ⟨((5185, 340, 2720), (-2380,
    -2329,
    4828), (1360, -5372, -1921)), 2, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0469 : BasePool := (.node gPool2p5_pool5_part_0467
    gPool2p5_pool5_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0470 : BasePool := (.leaf ⟨((-5085, 1530, 2490), (-2370,
    765,
    -5310), (-1710, -5610, -45)), 0, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0471 : BasePool := (.leaf ⟨((-2835, -3690, -3570), (2910,
    2205, -4590), (4230, -3990, 765)), 0, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0472 : BasePool := (.node gPool2p5_pool5_part_0470
    gPool2p5_pool5_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0473 : BasePool := (.node gPool2p5_pool5_part_0469
    gPool2p5_pool5_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0474 : BasePool := (.node gPool2p5_pool5_part_0466
    gPool2p5_pool5_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0475 : BasePool := (.node gPool2p5_pool5_part_0459
    gPool2p5_pool5_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0476 : BasePool := (.leaf ⟨((5325, 990, 2250), (-2250,
    4125,
    3510), (-990, -4050,
    4125)), 0, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0477 : BasePool := (.leaf ⟨((-5695, 340, 1360), (1292,
    -935,
    5644), (544, 5780, 833)), 4,
    3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0478 : BasePool := (.node gPool2p5_pool5_part_0476
    gPool2p5_pool5_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0479 : BasePool := (.leaf ⟨((5185, -340, 2720), (2380,
    -2329,
    -4828), (1360, 5372, -1921)), 4,
    6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0480 : BasePool := (.leaf ⟨((745, 3040, -4960), (4960,
    -2945,
    -1060), (-3040, -4060, -2945)), 2, 0,
    11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0481 : BasePool := (.node gPool2p5_pool5_part_0479
    gPool2p5_pool5_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0482 : BasePool := (.node gPool2p5_pool5_part_0478
    gPool2p5_pool5_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0483 : BasePool := (.leaf ⟨((4375, 3200, -2240), (3200,
    -4865,
    -700), (-2240, -700,
    -5375)), 3, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0484 : BasePool := (.leaf ⟨((1985, -2060, 5120), (-2420,
    -5215, -1160), (4960, -1720,
    -2615)), 3, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0485 : BasePool := (.node gPool2p5_pool5_part_0483
    gPool2p5_pool5_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0486 : BasePool := (.leaf ⟨((1855, 4940, -2560), (-4660,
    -95,
    -3560), (-3040,
    3160, 3895)), 4, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0487 : BasePool := (.leaf ⟨((3789, -3402, -2910), (-3798,
    -4461, 270), (-2370, 1710,
    -5085)), 0, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0488 : BasePool := (.node gPool2p5_pool5_part_0486
    gPool2p5_pool5_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0489 : BasePool := (.node gPool2p5_pool5_part_0485
    gPool2p5_pool5_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0490 : BasePool := (.node gPool2p5_pool5_part_0482
    gPool2p5_pool5_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0491 : BasePool := (.leaf ⟨((-2835, 1638, -4866), (-3690,
    -4515,
    630), (-3570, 3366, 3213)), 0, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0492 : BasePool := (.leaf ⟨((5085, -270, -2910), (-1710,
    4461,
    -3402),
    (2370, 3798, 3789)), 0, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0493 : BasePool := (.node gPool2p5_pool5_part_0491
    gPool2p5_pool5_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0494 : BasePool := (.leaf ⟨((-4275, -3882, 1026), (3990,
    -4275, 450),
    (450, 1026, 5757)), 0, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0495 : BasePool := (.leaf ⟨((675, -4650, 3510), (-5490,
    675,
    1950), (-1950,
    -3510, -4275)), 0, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0496 : BasePool := (.node gPool2p5_pool5_part_0494
    gPool2p5_pool5_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0497 : BasePool := (.node gPool2p5_pool5_part_0493
    gPool2p5_pool5_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0498 : BasePool := (.leaf ⟨((-2205, -3690, 3990), (2910,
    2835,
    4230), (-4590, 3570, 765)), 0, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0499 : BasePool := (.leaf ⟨((675, 1950, 5490), (-3510,
    -4275,
    1950),
    (4650, -3510, 675)), 0, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0500 : BasePool := (.node gPool2p5_pool5_part_0498
    gPool2p5_pool5_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0501 : BasePool := (.leaf ⟨((-851, -4370, 3818), (-5750,
    115,
    -1150),
    (782, -3910, -4301)), 2, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0502 : BasePool := (.leaf ⟨((-425, 3400, -4760), (136,
    4777,
    3400), (5848,
    136, -425)), 1, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0503 : BasePool := (.node gPool2p5_pool5_part_0501
    gPool2p5_pool5_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0504 : BasePool := (.node gPool2p5_pool5_part_0500
    gPool2p5_pool5_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0505 : BasePool := (.node gPool2p5_pool5_part_0497
    gPool2p5_pool5_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0506 : BasePool := (.node gPool2p5_pool5_part_0490
    gPool2p5_pool5_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0507 : BasePool := (.node gPool2p5_pool5_part_0475
    gPool2p5_pool5_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0508 : BasePool := (.node gPool2p5_pool5_part_0444
    gPool2p5_pool5_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0509 : BasePool := (.node gPool2p5_pool5_part_0381
    gPool2p5_pool5_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p5_pool5_part_0510 : BasePool := (.node gPool2p5_pool5_part_0254
    gPool2p5_pool5_part_0509)

/-- Generated certificate root. -/
noncomputable def pool5 : BasePool := gPool2p5_pool5_part_0510

theorem pool5_ok : poolValid 17 23 dirs17 dirs23 pool5 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
