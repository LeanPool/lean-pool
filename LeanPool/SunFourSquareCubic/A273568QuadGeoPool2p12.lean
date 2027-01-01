/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p12 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool12` for the quad geo pool2p12 case. -/
noncomputable abbrev gPool2p12_pool12Part0000 : BasePool := (.leaf ⟨((2585, -548, -5236), (-2980,
    -4961, -952), (-4340, 3080, -2465)), 3, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0001 : BasePool := (.leaf ⟨((5215, -2380, 1240), (2060,
    5287,
    1484), (-1720, -884, 5537)), 3, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0002 : BasePool := (.node gPool2p12_pool12Part0000
    gPool2p12_pool12Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0003 : BasePool := (.leaf ⟨((2215, -796, -5372), (-4540,
    -3455, -1360), (-2980, 4672, -1921)), 3, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0004 : BasePool := (.leaf ⟨((5665, -1516, 88), (340, 935,
    -5780), (1480, 5588, 991)), 3, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0005 : BasePool := (.node gPool2p12_pool12Part0003
    gPool2p12_pool12Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0006 : BasePool := (.node gPool2p12_pool12Part0002
    gPool2p12_pool12Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0007 : BasePool := (.leaf ⟨((2135, 1240, -5320),
    (-2200, -5033, -2056), (-5000, 2744, -1367)), 3, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0008 : BasePool := (.leaf ⟨((-5065, -2936, -352),
    (1160, -2615, 5120), (-2720, 4352, 2839)), 3, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0009 : BasePool := (.node gPool2p12_pool12Part0007
    gPool2p12_pool12Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0010 : BasePool := (.leaf ⟨((5815, 392, -656),
    (-520, 5719, -1192), (560, 1240, 5705)), 3, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0011 : BasePool := (.leaf ⟨((-5785, 964, -52), (-740,
    -4225, 4000), (620, 3952, 4289)), 3, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0012 : BasePool := (.node gPool2p12_pool12Part0010
    gPool2p12_pool12Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0013 : BasePool := (.node gPool2p12_pool12Part0009
    gPool2p12_pool12Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0014 : BasePool := (.node gPool2p12_pool12Part0006
    gPool2p12_pool12Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0015 : BasePool := (.leaf ⟨((4895, 1276,
    -2968), (1540, 3815, 4180), (2840, -4268, 2849)), 3, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0016 : BasePool := (.leaf ⟨((-5785, 940, -220),
    (-620, -2593, 5224), (740, 5176, 2657)), 3, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0017 : BasePool := (.node gPool2p12_pool12Part0015
    gPool2p12_pool12Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0018 : BasePool := (.leaf ⟨((3295, -3244, -3608),
    (340, 4505, -3740), (4840, 1892, 2719)), 3, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0019 : BasePool := (.leaf ⟨((4385, -3560, 1580), (2600,
    4447, 2804), (-2900, -1396, 4903)), 3, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0020 : BasePool := (.node gPool2p12_pool12Part0018
    gPool2p12_pool12Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0021 : BasePool := (.node gPool2p12_pool12Part0017
    gPool2p12_pool12Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0022 : BasePool := (.leaf ⟨((535, 5360, 2320),
    (2320, 1943, -5024), (-5360, 1376, -1943)), 3, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0023 : BasePool := (.leaf ⟨((2665, -3904, 3472),
    (2240, 4375, 3200), (-4720, -128, 3479)), 3, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0024 : BasePool := (.node gPool2p12_pool12Part0022
    gPool2p12_pool12Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0025 : BasePool := (.leaf ⟨((2135, 2680, -4760),
    (-3512, -3241, -3400), (-4184, 4088, 425)), 4, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0026 : BasePool := (.leaf ⟨((5287, 2516, -340), (-1684,
    4063, 3880), (1900, -3400, 4385)), 4, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0027 : BasePool := (.node gPool2p12_pool12Part0025
    gPool2p12_pool12Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0028 : BasePool := (.node gPool2p12_pool12Part0024
    gPool2p12_pool12Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0029 : BasePool := (.node gPool2p12_pool12Part0021
    gPool2p12_pool12Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0030 : BasePool := (.node gPool2p12_pool12Part0014
    gPool2p12_pool12Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0031 : BasePool := (.leaf ⟨((-4417, 544, 3820), (-3856,
    -833, -4340), (140, -5780, 985)), 4, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0032 : BasePool := (.leaf ⟨((353,
    -1496, -5660), (4504, -3553, 1220), (-3740, -4420, 935)), 4, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0033 : BasePool := (.node gPool2p12_pool12Part0031
    gPool2p12_pool12Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0034 : BasePool := (.leaf ⟨((-3785, 2720, 3560), (-4448,
    -2839, -2560), (536, -4352, 3895)), 4, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0035 : BasePool := (.leaf ⟨((5303, 2104, 1360), (2504,
    -4553, -2720), (80, 3040, -5015)), 4, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0036 : BasePool := (.node gPool2p12_pool12Part0034
    gPool2p12_pool12Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0037 : BasePool := (.node gPool2p12_pool12Part0033
    gPool2p12_pool12Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0038 : BasePool := (.leaf ⟨((-1375, 2200, 5260), (-808,
    5281, -2420), (-5644, -1292, -935)), 4, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0039 : BasePool := (.leaf ⟨((-4993, 3076, -80), (2524,
    4007,
    -3460), (-1760, -2980, -4735)), 4, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0040 : BasePool := (.node gPool2p12_pool12Part0038
    gPool2p12_pool12Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0041 : BasePool := (.leaf ⟨((2303, 1504, -5180), (-4496,
    3647, -940), (2980, 4340, 2585)), 4, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0042 : BasePool := (.leaf ⟨((4097, -1904, -3740), (896,
    5503, -1820), (4100, 700, 4135)), 4, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0043 : BasePool := (.node gPool2p12_pool12Part0041
    gPool2p12_pool12Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0044 : BasePool := (.node gPool2p12_pool12Part0040
    gPool2p12_pool12Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0045 : BasePool := (.node gPool2p12_pool12Part0037
    gPool2p12_pool12Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0046 : BasePool := (.leaf ⟨((-2593, 5176, 940), (-5224,
    -2657, 220), (620, -740, 5785)), 4, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0047 : BasePool := (.leaf ⟨((-3937, 3784, 2140), (2216,
    -737, 5380), (3740, 4420, -935)), 4, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0048 : BasePool := (.node gPool2p12_pool12Part0046
    gPool2p12_pool12Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0049 : BasePool := (.leaf ⟨((-5017, -2156, 2140), (2956,
    -4417, 2480), (700, 3200, 4865)), 4, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0050 : BasePool := (.leaf ⟨((-2527, 4564, 2680), (-5164,
    -2777, -140), (1160, -2420, 5215)), 4, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0051 : BasePool := (.node gPool2p12_pool12Part0049
    gPool2p12_pool12Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0052 : BasePool := (.node gPool2p12_pool12Part0048
    gPool2p12_pool12Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0053 : BasePool := (.leaf ⟨((5159, -1700, 2212), (-2788,
    -2975, 4216), (-100, -4760, -3425)), 4, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0054 : BasePool := (.leaf ⟨((-3295, 340, 4840), (3244,
    4505,
    1892), (-3608, 3740, -2719)), 4, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0055 : BasePool := (.node gPool2p12_pool12Part0053
    gPool2p12_pool12Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0056 : BasePool := (.leaf ⟨((2431, -4420, -2992), (5092,
    935, 2756), (-1600, -3740, 4225)), 4, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0057 : BasePool := (.leaf ⟨((-5705, -1360, -40), (784,
    -3145, -4888), (1112, -4760, 3241)), 4, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0058 : BasePool := (.node gPool2p12_pool12Part0056
    gPool2p12_pool12Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0059 : BasePool := (.node gPool2p12_pool12Part0055
    gPool2p12_pool12Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0060 : BasePool := (.node gPool2p12_pool12Part0052
    gPool2p12_pool12Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0061 : BasePool := (.node gPool2p12_pool12Part0045
    gPool2p12_pool12Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0062 : BasePool := (.node gPool2p12_pool12Part0030
    gPool2p12_pool12Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0063 : BasePool := (.leaf ⟨((-4169, 2840, -2992), (-3992,
    -1705, 3944), (1040, 4840,
    3145)), 4, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0064 : BasePool := (.leaf ⟨((2663, -4580, -2516), (4700,
    865, 3400), (-2284, -3560, 4063)),
    4, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0065 : BasePool := (.node gPool2p12_pool12Part0063
    gPool2p12_pool12Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0066 : BasePool := (.leaf ⟨((863, -3080, -4916), (4760,
    -2465, 2380), (-3316, -4340,
    2137)), 4, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0067 : BasePool := (.leaf ⟨((-4993, -80, 3076), (-1760,
    -4735, -2980), (2524, -3460,
    4007)), 4, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0068 : BasePool := (.node gPool2p12_pool12Part0066
    gPool2p12_pool12Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0069 : BasePool := (.node gPool2p12_pool12Part0065
    gPool2p12_pool12Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0070 : BasePool := (.leaf ⟨((3367, 1820, -4444), (4580,
    415,
    3640), (1444,
    -5560, -1183)), 4, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0071 : BasePool := (.leaf ⟨((-2527, 2680, 4564), (1160,
    5215, -2420), (-5164,
    -140, -2777)), 4, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0072 : BasePool := (.node gPool2p12_pool12Part0070
    gPool2p12_pool12Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0073 : BasePool := (.leaf ⟨((4825, 3260, -700), (3164,
    -4865, -848),
    (-1052, 320, -5761)), 4, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0074 : BasePool := (.leaf ⟨((5687, 760, 1216), (760,
    -5815,
    80), (1216, 80,
    -5737)), 4, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0075 : BasePool := (.node gPool2p12_pool12Part0073
    gPool2p12_pool12Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0076 : BasePool := (.node gPool2p12_pool12Part0072
    gPool2p12_pool12Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0077 : BasePool := (.node gPool2p12_pool12Part0069
    gPool2p12_pool12Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0078 : BasePool := (.leaf ⟨((3073, -4720, -1636), (3200,
    385,
    4900), (-3836, -3460, 2777)), 4, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0079 : BasePool := (.leaf ⟨((-3521, -3040, 3572), (-2128,
    -2945,
    -4604), (4180, -4060, 665)), 4, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0080 : BasePool := (.node gPool2p12_pool12Part0078
    gPool2p12_pool12Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0081 : BasePool := (.leaf ⟨((-5705, -40, -1360), (-1064,
    3785,
    4352), (848, 4480, -3689)), 4, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0082 : BasePool := (.leaf ⟨((-4961, -2980, -952), (-548,
    2585, -5236),
    (3080, -4340, -2465)), 4, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0083 : BasePool := (.node gPool2p12_pool12Part0081
    gPool2p12_pool12Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0084 : BasePool := (.node gPool2p12_pool12Part0080
    gPool2p12_pool12Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0085 : BasePool := (.leaf ⟨((-2201, 2420, 4868), (-5332,
    -1985, -1424), (1060, -4960, 2945)), 4, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0086 : BasePool := (.leaf ⟨((-577, -80, 5836), (2720,
    5185,
    340), (-5164, 2740, -473)), 4, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0087 : BasePool := (.node gPool2p12_pool12Part0085
    gPool2p12_pool12Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0088 : BasePool := (.leaf ⟨((-1847, 2240, 5096), (4480,
    3785,
    -40), (-3304, 3880, -2903)), 4, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0089 : BasePool := (.leaf ⟨((-5593, -1700, -476), (1220,
    -4865, 3040),
    (-1276, 2800, 4993)), 4, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0090 : BasePool := (.node gPool2p12_pool12Part0088
    gPool2p12_pool12Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0091 : BasePool := (.node gPool2p12_pool12Part0087
    gPool2p12_pool12Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0092 : BasePool := (.node gPool2p12_pool12Part0084
    gPool2p12_pool12Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0093 : BasePool := (.node gPool2p12_pool12Part0077
    gPool2p12_pool12Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0094 : BasePool := (.leaf ⟨((1831, -2980,
    -4708), (-892, 4735, -3344), (5500, 1760, 1025)), 4, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0095 : BasePool := (.leaf ⟨((2593, 620, -5224),
    (-940, 5785, 220), (5176, 740, 2657)), 4, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0096 : BasePool := (.node gPool2p12_pool12Part0094
    gPool2p12_pool12Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0097 : BasePool := (.leaf ⟨((-5593, -1700, -476),
    (380, 385, -5840), (1724, -5600, -257)), 4, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0098 : BasePool := (.leaf ⟨((-767, 5120, 2756), (-5680,
    -65, -1460), (-1244, -2860, 4967)), 4, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0099 : BasePool := (.node gPool2p12_pool12Part0097
    gPool2p12_pool12Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0100 : BasePool := (.node gPool2p12_pool12Part0096
    gPool2p12_pool12Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0101 : BasePool := (.leaf ⟨((-5033, -2200,
    -2056), (1240, 2135, -5320), (2744, -5000, -1367)), 4, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0102 : BasePool := (.leaf ⟨((2023, -5500,
    236), (-1700, -385, 5600), (-5236, -2000, -1727)), 4, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0103 : BasePool := (.node gPool2p12_pool12Part0101
    gPool2p12_pool12Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0104 : BasePool := (.leaf ⟨((535,
    -4624, -3568), (3440, 3145, -3560), (4720, -1768, 2999)), 4, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0105 : BasePool := (.leaf ⟨((2945, -3332,
    -3824), (4060, 4199, -532), (3040, -2380, 4415)), 4, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0106 : BasePool := (.node gPool2p12_pool12Part0104
    gPool2p12_pool12Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0107 : BasePool := (.node gPool2p12_pool12Part0103
    gPool2p12_pool12Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0108 : BasePool := (.node gPool2p12_pool12Part0100
    gPool2p12_pool12Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0109 : BasePool := (.leaf ⟨((-2585, 4076, 3332), (940,
    -3295, 4760), (5180, 2632, 799)), 4, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0110 : BasePool := (.leaf ⟨((-4385,
    2732, -2776), (-3820, -2201, 3868), (760, 4700, 3425)), 4, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0111 : BasePool := (.node gPool2p12_pool12Part0109
    gPool2p12_pool12Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0112 : BasePool := (.leaf ⟨((5735,
    4, 1228), (-1060, -2945, 4960), (620, -5072, -2879)), 4, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0113 : BasePool := (.leaf ⟨((-5785, -620,
    -740), (-940, 2593, 5176), (-220, 5224, -2657)), 4, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0114 : BasePool := (.node gPool2p12_pool12Part0112
    gPool2p12_pool12Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0115 : BasePool := (.node gPool2p12_pool12Part0111
    gPool2p12_pool12Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0116 : BasePool := (.leaf ⟨((3785,
    3880, -2240), (-40, -2903, -5096), (-4480, 3304, -1847)), 4, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0117 : BasePool := (.leaf ⟨((-2585, 4988,
    -1684), (3580, 3041, 3512), (3860, 520, -4385)), 4, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0118 : BasePool := (.node gPool2p12_pool12Part0116
    gPool2p12_pool12Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0119 : BasePool := (.leaf ⟨((5215, 2612,
    -616), (-2420, 5159, 1388), (1160, -980, 5665)), 4, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0120 : BasePool := (.leaf ⟨((-4865, 3200, -700),
    (1360, 833, -5644), (-2980, -4844, -1433)), 4, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0121 : BasePool := (.node gPool2p12_pool12Part0119
    gPool2p12_pool12Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0122 : BasePool := (.node gPool2p12_pool12Part0118
    gPool2p12_pool12Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0123 : BasePool := (.node gPool2p12_pool12Part0115
    gPool2p12_pool12Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0124 : BasePool := (.node gPool2p12_pool12Part0108
    gPool2p12_pool12Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0125 : BasePool := (.node gPool2p12_pool12Part0093
    gPool2p12_pool12Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0126 : BasePool := (.node gPool2p12_pool12Part0062
    gPool2p12_pool12Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0127 : BasePool := (.leaf ⟨((2945, 4, -5072), (1060,
    5735,
    620), (4960, -1228, 2879)), 4, 6, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0128 : BasePool := (.leaf ⟨((-2335, 40, 5380), (-5240,
    1313,
    -2284), (-1220, -5716, -487)), 4, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0129 : BasePool := (.node gPool2p12_pool12Part0127
    gPool2p12_pool12Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0130 : BasePool := (.leaf ⟨((-5735, -436, 1148), (140,
    5215,
    2680), (-1220, 2648, -5089)), 4, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0131 : BasePool := (.leaf ⟨((4735, 3344, -892), (-1760,
    1025, -5500), (-2980, 4708, 1831)), 4, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0132 : BasePool := (.node gPool2p12_pool12Part0130
    gPool2p12_pool12Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0133 : BasePool := (.node gPool2p12_pool12Part0129
    gPool2p12_pool12Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0134 : BasePool := (.leaf ⟨((-5185, -2732, -224), (-2380,
    4249, 3268), (-1360, 2980, -4865)), 4, 6,
    17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0135 : BasePool := (.leaf ⟨((5185, 80, -2740), (-2720,
    -577,
    -5164), (-340, 5836, -473)), 4, 6, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0136 : BasePool := (.node gPool2p12_pool12Part0134
    gPool2p12_pool12Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0137 : BasePool := (.leaf ⟨((-3105, -4140, -2760),
    (-4140,
    345, 4140), (-2760, 4140, -3105)), 0, 0,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0138 : BasePool := (.leaf ⟨((-3565, -3910, 2530), (1610,
    1955, 5290), (-4370, 3910, -115)), 2, 0, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0139 : BasePool := (.node gPool2p12_pool12Part0137
    gPool2p12_pool12Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0140 : BasePool := (.node gPool2p12_pool12Part0136
    gPool2p12_pool12Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0141 : BasePool := (.node gPool2p12_pool12Part0133
    gPool2p12_pool12Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0142 : BasePool := (.leaf ⟨((-3565, -2530, 3910), (4370,
    -115, 3910), (-1610, 5290,
    1955)), 2, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0143 : BasePool := (.leaf ⟨((5405, 1610, -1610), (-1610,
    5635, 230), (1610, 230, 5635)), 2,
    0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0144 : BasePool := (.node gPool2p12_pool12Part0142
    gPool2p12_pool12Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0145 : BasePool := (.leaf ⟨((-4505, 340, -3740), (3740,
    935,
    -4420), (340, -5780, -935)), 1, 0,
    0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0146 : BasePool := (.leaf ⟨((5015, -2720, 1360), (2720,
    5185, 340), (-1360, 340, 5695)), 4, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0147 : BasePool := (.node gPool2p12_pool12Part0145
    gPool2p12_pool12Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0148 : BasePool := (.node gPool2p12_pool12Part0144
    gPool2p12_pool12Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0149 : BasePool := (.leaf ⟨((-5175, 0, 2760), (-2208,
    -3519,
    -4140), (1656, -4692, 3105)), 0, 1, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0150 : BasePool := (.leaf ⟨((5015, -1360, -2720), (1360,
    5695, -340), (2720, -340, 5185)), 2, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0151 : BasePool := (.node gPool2p12_pool12Part0149
    gPool2p12_pool12Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0152 : BasePool := (.leaf ⟨((-2975, -4760, 1700), (3400,
    -425, 4760), (-3740, 3400, 2975)), 2, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0153 : BasePool := (.leaf ⟨((-4505, -3740, -340), (340,
    -935, 5780), (-3740, 4420, 935)), 2, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0154 : BasePool := (.node gPool2p12_pool12Part0152
    gPool2p12_pool12Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0155 : BasePool := (.node gPool2p12_pool12Part0151
    gPool2p12_pool12Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0156 : BasePool := (.node gPool2p12_pool12Part0148
    gPool2p12_pool12Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0157 : BasePool := (.node gPool2p12_pool12Part0141
    gPool2p12_pool12Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0158 : BasePool := (.leaf ⟨((-4947, 2754, -1530), (-2754,
    -2397, 4590), (1530, 4590,
    3315)), 0, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0159 : BasePool := (.leaf ⟨((3213, -3366, 3570), (-1734,
    3213, 4590), (-4590, -3570, 765)),
    0, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0160 : BasePool := (.node gPool2p12_pool12Part0158
    gPool2p12_pool12Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0161 : BasePool := (.leaf ⟨((765, 3570, 4590), (4590,
    -3213,
    1734), (3570, 3366, -3213)), 0,
    6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0162 : BasePool := (.leaf ⟨((-1683, -5610, -306), (-1530,
    765, -5610), (5406, -1530, -1683)), 0, 3, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0163 : BasePool := (.node gPool2p12_pool12Part0161
    gPool2p12_pool12Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0164 : BasePool := (.node gPool2p12_pool12Part0160
    gPool2p12_pool12Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0165 : BasePool := (.leaf ⟨((5313, 0, -2484), (0, 5865,
    0),
    (2484, 0, 5313)), 0, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0166 : BasePool := (.leaf ⟨((4029, -1530, 3978), (3978,
    3315, -2754), (-1530, 4590, 3315)), 0, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0167 : BasePool := (.node gPool2p12_pool12Part0165
    gPool2p12_pool12Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0168 : BasePool := (.leaf ⟨((-765, -4590, -3570), (-1290,
    3645, -4410), (5670, 210, -1485)), 0, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0169 : BasePool := (.leaf ⟨((-2205, -3690, -3990), (2910,
    2835, -4230), (4590, -3570, 765)), 0, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0170 : BasePool := (.node gPool2p12_pool12Part0168
    gPool2p12_pool12Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0171 : BasePool := (.node gPool2p12_pool12Part0167
    gPool2p12_pool12Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0172 : BasePool := (.node gPool2p12_pool12Part0164
    gPool2p12_pool12Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0173 : BasePool := (.leaf ⟨((4125, 2250, -3510), (-990,
    5325, 2250), (4050, -990, 4125)), 0, 0, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0174 : BasePool := (.leaf ⟨((3565, -2530, 3910), (-3910,
    -4301, 782), (2530, -3082, -4301)), 3, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0175 : BasePool := (.node gPool2p12_pool12Part0173
    gPool2p12_pool12Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0176 : BasePool := (.leaf ⟨((4301, 2530, -3082), (3910,
    -3565, 2530), (-782, -3910, -4301)), 3, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0177 : BasePool := (.leaf ⟨((-4163, 3910, -1334), (-3266,
    -1955, 4462), (2530, 3910, 3565)), 1, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0178 : BasePool := (.node gPool2p12_pool12Part0176
    gPool2p12_pool12Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0179 : BasePool := (.node gPool2p12_pool12Part0175
    gPool2p12_pool12Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0180 : BasePool := (.leaf ⟨((3565, 3910, 2530), (2530,
    -4301, 3082), (3910, -782, -4301)), 1, 5, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0181 : BasePool := (.leaf ⟨((-3565, 2530, -3910), (1334,
    -4163, -3910), (-4462, -3266, 1955)), 3, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0182 : BasePool := (.node gPool2p12_pool12Part0180
    gPool2p12_pool12Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0183 : BasePool := (.leaf ⟨((1955, 5290, 1610), (-5474,
    2093, -230), (-782, -1426, 5635)), 3, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0184 : BasePool := (.leaf ⟨((4531, -1610, 3358), (-1150,
    -5635, -1150), (3542, 230, -4669)), 1, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0185 : BasePool := (.node gPool2p12_pool12Part0183
    gPool2p12_pool12Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0186 : BasePool := (.node gPool2p12_pool12Part0182
    gPool2p12_pool12Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0187 : BasePool := (.node gPool2p12_pool12Part0179
    gPool2p12_pool12Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0188 : BasePool := (.node gPool2p12_pool12Part0172
    gPool2p12_pool12Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0189 : BasePool := (.node gPool2p12_pool12Part0157
    gPool2p12_pool12Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0190 : BasePool := (.leaf ⟨((-1955, -782, -5474), (-1610,
    5635, -230), (5290,
    1426, -2093)), 1, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0191 : BasePool := (.leaf ⟨((-3059, -4738, 1610), (-2438,
    3059, 4370), (-4370, 1610,
    -3565)), 4, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0192 : BasePool := (.node gPool2p12_pool12Part0190
    gPool2p12_pool12Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0193 : BasePool := (.leaf ⟨((5085, -270, 2910), (870,
    5715,
    -990), (-2790, 1290,
    4995)), 0, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0194 : BasePool := (.leaf ⟨((-5405, 2254, 322), (1610,
    3197,
    4646), (1610, 4370, -3565)),
    1, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0195 : BasePool := (.node gPool2p12_pool12Part0193
    gPool2p12_pool12Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0196 : BasePool := (.node gPool2p12_pool12Part0192
    gPool2p12_pool12Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0197 : BasePool := (.leaf ⟨((-5267, 506, -2530), (2530,
    -115, -5290), (-506, -5842,
    -115)), 4, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0198 : BasePool := (.leaf ⟨((-851, -3818, -4370), (782,
    4301, -3910), (5750, -1150, -115)),
    1, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0199 : BasePool := (.node gPool2p12_pool12Part0197
    gPool2p12_pool12Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0200 : BasePool := (.leaf ⟨((-5635, -1150, 1150), (-1610,
    4531, -3358), (-230, -3542,
    -4669)), 2, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0201 : BasePool := (.leaf ⟨((-115, 2530, 5290), (506,
    -5267,
    2530), (5842, 506, -115)), 4,
    1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0202 : BasePool := (.node gPool2p12_pool12Part0200
    gPool2p12_pool12Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0203 : BasePool := (.node gPool2p12_pool12Part0199
    gPool2p12_pool12Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0204 : BasePool := (.node gPool2p12_pool12Part0196
    gPool2p12_pool12Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0205 : BasePool := (.leaf ⟨((4669, 3542, 230), (-3358,
    4531,
    -1610), (-1150,
    1150, 5635)), 4, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0206 : BasePool := (.leaf ⟨((-3197, -2254, 4370), (-1610,
    5405, 1610), (-4646, -322,
    -3565)), 4, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0207 : BasePool := (.node gPool2p12_pool12Part0205
    gPool2p12_pool12Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0208 : BasePool := (.leaf ⟨((-1155, -5490, 1710), (-4410,
    1965, 3330), (-3690,
    -630, -4515)), 0, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0209 : BasePool := (.leaf ⟨((1965, 4770, -2790), (1530,
    -3315, -4590), (-5310, 810,
    -2355)), 0, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0210 : BasePool := (.node gPool2p12_pool12Part0208
    gPool2p12_pool12Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0211 : BasePool := (.node gPool2p12_pool12Part0207
    gPool2p12_pool12Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0212 : BasePool := (.leaf ⟨((1965, 2790, 4770), (5310,
    -2355, -810),
    (1530, 4590, -3315)), 0, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0213 : BasePool := (.leaf ⟨((-4301, 1150, 3818), (-3910,
    -115, -4370),
    (-782, -5750, 851)), 2, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0214 : BasePool := (.node gPool2p12_pool12Part0212
    gPool2p12_pool12Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0215 : BasePool := (.leaf ⟨((115, 1150, 5750), (5290,
    2461,
    -598),
    (-2530, 5198, -989)), 2, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0216 : BasePool := (.leaf ⟨((4669, -3358, -1150), (-3542,
    -4531, -1150),
    (-230, 1610, -5635)), 4, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0217 : BasePool := (.node gPool2p12_pool12Part0215
    gPool2p12_pool12Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0218 : BasePool := (.node gPool2p12_pool12Part0214
    gPool2p12_pool12Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0219 : BasePool := (.node gPool2p12_pool12Part0211
    gPool2p12_pool12Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0220 : BasePool := (.node gPool2p12_pool12Part0204
    gPool2p12_pool12Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0221 : BasePool := (.leaf ⟨((1965, 5310,
    -1530), (-2790, 2355, 4590), (4770, -810, 3315)), 0, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0222 : BasePool := (.leaf ⟨((-5805, -810, 210),
    (210, -2835, -5130), (810, -5070, 2835)), 0, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0223 : BasePool := (.node gPool2p12_pool12Part0221
    gPool2p12_pool12Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0224 : BasePool := (.leaf ⟨((2329, 4828, 2380),
    (5372, -1921, -1360), (-340, 2720, -5185)), 1, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0225 : BasePool := (.leaf ⟨((765, 3990, 4230), (-4590,
    -2205, 2910), (3570, -3690, 2835)), 0, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0226 : BasePool := (.node gPool2p12_pool12Part0224
    gPool2p12_pool12Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0227 : BasePool := (.node gPool2p12_pool12Part0223
    gPool2p12_pool12Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0228 : BasePool := (.leaf ⟨((5635, -230, 1610),
    (-1150, -4669, 3358), (1150, -3542, -4531)), 2, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0229 : BasePool := (.leaf ⟨((-2975, -4964, 952),
    (1700, -2023, -5236), (4760, -2380, 2465)), 1, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0230 : BasePool := (.node gPool2p12_pool12Part0228
    gPool2p12_pool12Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0231 : BasePool := (.leaf ⟨((3383, -3944, 2720),
    (4760, 3145, -1360), (-544, 2992, 5015)), 3, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0232 : BasePool := (.leaf ⟨((-5185, 2720, -340), (1904,
    4097, 3740), (1972, 3196, -4505)), 1, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0233 : BasePool := (.node gPool2p12_pool12Part0231
    gPool2p12_pool12Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0234 : BasePool := (.node gPool2p12_pool12Part0230
    gPool2p12_pool12Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0235 : BasePool := (.node gPool2p12_pool12Part0227
    gPool2p12_pool12Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0236 : BasePool := (.leaf ⟨((-2975,
    -3740, 3400), (4828, -935, 3196), (-1496, 4420, 3553)), 1, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0237 : BasePool := (.leaf ⟨((-765, -1530,
    -5610), (5730, 765, -990), (990, -5610, 1395)), 0, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0238 : BasePool := (.node gPool2p12_pool12Part0236
    gPool2p12_pool12Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0239 : BasePool := (.leaf ⟨((3645, -1290,
    4410), (-4590, -765, 3570), (-210, -5670, -1485)), 0, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0240 : BasePool := (.leaf ⟨((-2975, 3400,
    -3740), (4216, 4063, 340), (2788, -2516, -4505)), 1, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0241 : BasePool := (.node gPool2p12_pool12Part0239
    gPool2p12_pool12Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0242 : BasePool := (.node gPool2p12_pool12Part0238
    gPool2p12_pool12Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0243 : BasePool := (.leaf ⟨((-2975, 952, -4964), (4760,
    2465, -2380), (1700, -5236, -2023)), 1, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0244 : BasePool := (.leaf ⟨((-935, -5780, 340), (-340,
    -289,
    -5848), (5780, -952, -289)), 1, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0245 : BasePool := (.node gPool2p12_pool12Part0243
    gPool2p12_pool12Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0246 : BasePool := (.leaf ⟨((3553, 3196, -3400), (4420,
    -935, 3740), (1496, -4828, -2975)), 2, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0247 : BasePool := (.leaf ⟨((-3145, -4760, -1360), (1768,
    425, -5576), (4624, -3400, 1207)), 3, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0248 : BasePool := (.node gPool2p12_pool12Part0246
    gPool2p12_pool12Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0249 : BasePool := (.node gPool2p12_pool12Part0245
    gPool2p12_pool12Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0250 : BasePool := (.node gPool2p12_pool12Part0242
    gPool2p12_pool12Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0251 : BasePool := (.node gPool2p12_pool12Part0235
    gPool2p12_pool12Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0252 : BasePool := (.node gPool2p12_pool12Part0220
    gPool2p12_pool12Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0253 : BasePool := (.node gPool2p12_pool12Part0189
    gPool2p12_pool12Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0254 : BasePool := (.node gPool2p12_pool12Part0126
    gPool2p12_pool12Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0255 : BasePool := (.leaf ⟨((-5185, 2380, -1360), (340,
    -2329, -5372),
    (-2720, -4828, 1921)), 3, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0256 : BasePool := (.leaf ⟨((-2975, -5032, 476), (-4760,
    2975, 1700),
    (-1700, 476, -5593)), 4, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0257 : BasePool := (.node gPool2p12_pool12Part0255
    gPool2p12_pool12Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0258 : BasePool := (.leaf ⟨((-5593, 1700, 476), (-476,
    -2975, 5032),
    (1700, 4760, 2975)), 1, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0259 : BasePool := (.leaf ⟨((3689, -1360, 4352), (1360,
    -5015, -2720), (4352,
    2720, -2839)), 1, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0260 : BasePool := (.node gPool2p12_pool12Part0258
    gPool2p12_pool12Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0261 : BasePool := (.node gPool2p12_pool12Part0257
    gPool2p12_pool12Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0262 : BasePool := (.leaf ⟨((-5015, -2720, 1360), (2720,
    -2839,
    4352), (-1360, 4352, 3689)), 1, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0263 : BasePool := (.leaf ⟨((-4063, 2516, 3400), (-340,
    4505, -3740),
    (-4216, -2788, -2975)), 2, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0264 : BasePool := (.node gPool2p12_pool12Part0262
    gPool2p12_pool12Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0265 : BasePool := (.leaf ⟨((-5593, 476, -1700), (-1700,
    -2975,
    4760), (-476, 5032, 2975)), 2, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0266 : BasePool := (.leaf ⟨((-5015, -2992, 544), (1360,
    -3145, -4760),
    (2720, -3944, 3383)), 3, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0267 : BasePool := (.node gPool2p12_pool12Part0265
    gPool2p12_pool12Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0268 : BasePool := (.node gPool2p12_pool12Part0264
    gPool2p12_pool12Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0269 : BasePool := (.node gPool2p12_pool12Part0261
    gPool2p12_pool12Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0270 : BasePool := (.leaf ⟨((-3645, -210, -4590),
    (-4410, -1485, 3570), (-1290, 5670, 765)), 0, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0271 : BasePool := (.leaf ⟨((-5015, 544, 2992), (2720,
    3383, 3944), (-1360, 4760, -3145)), 1, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0272 : BasePool := (.node gPool2p12_pool12Part0270
    gPool2p12_pool12Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0273 : BasePool := (.leaf ⟨((-5695, 884, -1088), (-340,
    -5287, -2516), (-1360, -2380, 5185)), 2, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0274 : BasePool := (.leaf ⟨((-935, -5780, -340), (-340,
    -289,
    5848), (-5780, 952, -289)), 2, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0275 : BasePool := (.node gPool2p12_pool12Part0273
    gPool2p12_pool12Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0276 : BasePool := (.node gPool2p12_pool12Part0272
    gPool2p12_pool12Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0277 : BasePool := (.leaf ⟨((425, -136, 5848), (3400,
    4777, -136), (-4760, 3400, 425)), 2, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0278 : BasePool := (.leaf ⟨((2329, 340, 5372), (2380,
    5185,
    -1360), (-4828, 2720, 1921)), 2, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0279 : BasePool := (.node gPool2p12_pool12Part0277
    gPool2p12_pool12Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0280 : BasePool := (.leaf ⟨((-833, -5780, -544), (-5644,
    935,
    -1292), (1360, 340, -5695)), 2, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0281 : BasePool := (.leaf ⟨((4505, -2788, -2516), (-3740,
    -2975,
    -3400), (340, 4216, -4063)), 2, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0282 : BasePool := (.node gPool2p12_pool12Part0280
    gPool2p12_pool12Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0283 : BasePool := (.node gPool2p12_pool12Part0279
    gPool2p12_pool12Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0284 : BasePool := (.node gPool2p12_pool12Part0276
    gPool2p12_pool12Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0285 : BasePool := (.node gPool2p12_pool12Part0269
    gPool2p12_pool12Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0286 : BasePool := (.leaf ⟨((-2975,
    1700, -4760), (-476, -5593, -1700), (-5032, -476, 2975)), 3, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0287 : BasePool := (.leaf ⟨((-5085, 2490,
    -1530), (-1710, -45, 5610), (2370, 5310, 765)), 0, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0288 : BasePool := (.node gPool2p12_pool12Part0286
    gPool2p12_pool12Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0289 : BasePool := (.leaf ⟨((-4825, -700,
    3260), (-1900, -4135, -3700), (2740, -4100, 3175)), 1, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0290 : BasePool := (.leaf ⟨((-5375, 700,
    -2240), (-700, 4865, 3200), (2240, 3200, -4375)), 1, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0291 : BasePool := (.node gPool2p12_pool12Part0289
    gPool2p12_pool12Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0292 : BasePool := (.node gPool2p12_pool12Part0288
    gPool2p12_pool12Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0293 : BasePool := (.leaf ⟨((1865, 5360, 1480), (80,
    1535,
    -5660), (-5560, 1820, 415)), 2, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0294 : BasePool := (.leaf ⟨((-95,
    -3560, -4660), (-3160, -3895, 3040), (-4940, 2560, -1855)), 2, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0295 : BasePool := (.node gPool2p12_pool12Part0293
    gPool2p12_pool12Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0296 : BasePool := (.leaf ⟨((2615, 5120, -1160), (-4960,
    1985, -2420), (-1720, 2060, 5215)), 2, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0297 : BasePool := (.leaf ⟨((2135, 1240, 5320), (2680,
    -5215, 140), (4760, 2380, -2465)), 4, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0298 : BasePool := (.node gPool2p12_pool12Part0296
    gPool2p12_pool12Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0299 : BasePool := (.node gPool2p12_pool12Part0295
    gPool2p12_pool12Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0300 : BasePool := (.node gPool2p12_pool12Part0292
    gPool2p12_pool12Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0301 : BasePool := (.leaf ⟨((5065, -1480, -2560), (-1160,
    -5665, 980), (-2720, -340, -5185)), 4, 0, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0302 : BasePool := (.leaf ⟨((-3415, -3080, 3640), (4760,
    -2465, 2380), (280, 4340, 3935)), 4, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0303 : BasePool := (.node gPool2p12_pool12Part0301
    gPool2p12_pool12Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0304 : BasePool := (.leaf ⟨((5185, -2320, 1460), (1360,
    -535, -5680), (2380, 5360, 65)), 4, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0305 : BasePool := (.leaf ⟨((665, 740, 5780), (5420,
    -2215,
    -340), (2140, 5380, -935)), 1, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0306 : BasePool := (.node gPool2p12_pool12Part0304
    gPool2p12_pool12Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0307 : BasePool := (.node gPool2p12_pool12Part0303
    gPool2p12_pool12Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0308 : BasePool := (.leaf ⟨((2665, -2240, 4720), (5120,
    65,
    -2860), (1040, 5420, 1985)), 1, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0309 : BasePool := (.leaf ⟨((4865, -700, 3200), (700,
    -5375,
    -2240), (3200, 2240, -4375)), 1, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0310 : BasePool := (.node gPool2p12_pool12Part0308
    gPool2p12_pool12Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0311 : BasePool := (.leaf ⟨((5185, 2740, -80), (-2380,
    4415,
    -3040), (-1360, 2720, 5015)), 1, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0312 : BasePool := (.leaf ⟨((-3145, 1040, -4840), (1360,
    5695, 340), (4760, -940, -3295)), 1, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0313 : BasePool := (.node gPool2p12_pool12Part0311
    gPool2p12_pool12Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0314 : BasePool := (.node gPool2p12_pool12Part0310
    gPool2p12_pool12Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0315 : BasePool := (.node gPool2p12_pool12Part0307
    gPool2p12_pool12Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0316 : BasePool := (.node gPool2p12_pool12Part0300
    gPool2p12_pool12Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0317 : BasePool := (.node gPool2p12_pool12Part0285
    gPool2p12_pool12Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0318 : BasePool := (.leaf ⟨((-4265, 1720, -3640), (3560,
    -865, -4580), (-1880, -5540,
    -415)), 2, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0319 : BasePool := (.leaf ⟨((-5735, 140, -1220), (1180,
    -985, -5660), (-340, -5780, 935)),
    3, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0320 : BasePool := (.node gPool2p12_pool12Part0318
    gPool2p12_pool12Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0321 : BasePool := (.leaf ⟨((-2465, -2380, -4760), (-140,
    -5215, 2680), (-5320, 1240,
    2135)), 3, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0322 : BasePool := (.leaf ⟨((5185, -340, -2720), (-1580,
    4385, -3560), (2240, 3880, 3785)),
    3, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0323 : BasePool := (.node gPool2p12_pool12Part0321
    gPool2p12_pool12Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0324 : BasePool := (.node gPool2p12_pool12Part0320
    gPool2p12_pool12Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0325 : BasePool := (.leaf ⟨((-5815, -560, -520), (80,
    -4415,
    3860), (-760, 3820,
    4385)), 3, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0326 : BasePool := (.leaf ⟨((-2335, 40, -5380), (-4120,
    -3785, 1760), (-3460, 4480,
    1535)), 3, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0327 : BasePool := (.node gPool2p12_pool12Part0325
    gPool2p12_pool12Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0328 : BasePool := (.leaf ⟨((4735, 80, 3460), (3440, 535,
    -4720), (-380, 5840,
    385)), 3, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0329 : BasePool := (.leaf ⟨((2615, 4000, 3400), (-1600,
    4225, -3740), (-5000, 740, 2975)),
    4, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0330 : BasePool := (.node gPool2p12_pool12Part0328
    gPool2p12_pool12Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0331 : BasePool := (.node gPool2p12_pool12Part0327
    gPool2p12_pool12Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0332 : BasePool := (.node gPool2p12_pool12Part0324
    gPool2p12_pool12Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0333 : BasePool := (.leaf ⟨((5785, 620, 740), (740,
    -5735,
    -980), (620,
    1060, -5735)), 4, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0334 : BasePool := (.leaf ⟨((-5375, 2240, -700), (2240,
    4375, -3200), (-700, -3200,
    -4865)), 4, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0335 : BasePool := (.node gPool2p12_pool12Part0333
    gPool2p12_pool12Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0336 : BasePool := (.leaf ⟨((4505, -2060, -3140), (3740,
    2905, 3460), (340, -4660,
    3545)), 4, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0337 : BasePool := (.leaf ⟨((425, 5800, 760), (-3400,
    865,
    -4700), (-4760, -100, 3425)),
    4, 0, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0338 : BasePool := (.node gPool2p12_pool12Part0336
    gPool2p12_pool12Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0339 : BasePool := (.node gPool2p12_pool12Part0335
    gPool2p12_pool12Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0340 : BasePool := (.leaf ⟨((1055, 4760, 3260), (3560,
    -3145, 3440), (4540, 1360,
    -3455)), 1, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0341 : BasePool := (.leaf ⟨((2585, 5180, -940), (-5260,
    2585, -220), (220, 940, 5785)), 1,
    0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0342 : BasePool := (.node gPool2p12_pool12Part0340
    gPool2p12_pool12Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0343 : BasePool := (.leaf ⟨((3785, -4480, -40), (1760,
    1535,
    -5380), (4120, 3460, 2335)), 1,
    0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0344 : BasePool := (.leaf ⟨((-5815, -520, 560), (-760,
    4385,
    -3820), (-80, -3860, -4415)), 1, 0, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0345 : BasePool := (.node gPool2p12_pool12Part0343
    gPool2p12_pool12Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0346 : BasePool := (.node gPool2p12_pool12Part0342
    gPool2p12_pool12Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0347 : BasePool := (.node gPool2p12_pool12Part0339
    gPool2p12_pool12Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0348 : BasePool := (.node gPool2p12_pool12Part0332
    gPool2p12_pool12Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0349 : BasePool := (.leaf ⟨((4225, 4000, -740), (1600,
    -2615, -5000),
    (-3740, 3400, -2975)), 1, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0350 : BasePool := (.leaf ⟨((-5815, -760, -80), (-520,
    4385,
    -3860), (560,
    -3820, -4415)), 2, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0351 : BasePool := (.node gPool2p12_pool12Part0349
    gPool2p12_pool12Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0352 : BasePool := (.leaf ⟨((-4895, 760, 3140), (-2840,
    1705, -4840),
    (-1540, -5560, -1055)), 2, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0353 : BasePool := (.leaf ⟨((2465, 140, 5320), (2380,
    5215,
    -1240), (-4760,
    2680, 2135)), 2, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0354 : BasePool := (.node gPool2p12_pool12Part0352
    gPool2p12_pool12Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0355 : BasePool := (.node gPool2p12_pool12Part0351
    gPool2p12_pool12Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0356 : BasePool := (.leaf ⟨((-3935, -2380, 3640), (-4340,
    2465,
    -3080), (-280, -4760, -3415)), 3, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0357 : BasePool := (.leaf ⟨((65, 2380, 5360), (1460,
    5185,
    -2320),
    (-5680, 1360, -535)), 3, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0358 : BasePool := (.node gPool2p12_pool12Part0356
    gPool2p12_pool12Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0359 : BasePool := (.leaf ⟨((3545, 4660, -340), (-3460,
    2905, 3740),
    (3140, -2060, 4505)), 3, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0360 : BasePool := (.leaf ⟨((-4265, 3560, -1880), (1720,
    -865, -5540), (-3640,
    -4580, -415)), 3, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0361 : BasePool := (.node gPool2p12_pool12Part0359
    gPool2p12_pool12Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0362 : BasePool := (.node gPool2p12_pool12Part0358
    gPool2p12_pool12Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0363 : BasePool := (.node gPool2p12_pool12Part0355
    gPool2p12_pool12Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0364 : BasePool := (.leaf ⟨((-5215, -1160, 2420), (-1720,
    -2615, -4960), (2060, -5120, 1985)), 3, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0365 : BasePool := (.leaf ⟨((-5185, 2560, 980), (2720,
    5065,
    1160), (-340, 1480, -5665)), 3, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0366 : BasePool := (.node gPool2p12_pool12Part0364
    gPool2p12_pool12Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0367 : BasePool := (.leaf ⟨((-385, -5600, -1700), (-3200,
    -1225, 4760), (-4900, 1240, -2975)), 4, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0368 : BasePool := (.leaf ⟨((-2215, -5420, 340), (-740,
    665,
    5780), (-5380, 2140, -935)), 4, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0369 : BasePool := (.node gPool2p12_pool12Part0367
    gPool2p12_pool12Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0370 : BasePool := (.node gPool2p12_pool12Part0366
    gPool2p12_pool12Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0371 : BasePool := (.leaf ⟨((-1975, 2800, -4760),
    (2800, 4865, 1700), (4760, -1700, -2975)), 4, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0372 : BasePool := (.leaf ⟨((-3415, -4760, 280), (-3080,
    2465, 4340), (-3640, 2380, -3935)), 4, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0373 : BasePool := (.node gPool2p12_pool12Part0371
    gPool2p12_pool12Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0374 : BasePool := (.leaf ⟨((-4515, 630, 3690), (3366,
    3213, 3570), (-1638, 4866, -2835)), 0, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0375 : BasePool := (.leaf ⟨((3645, 4410, -1290), (3546,
    -3747,
    -2790), (-2922, 954, -4995)), 0, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0376 : BasePool := (.node gPool2p12_pool12Part0374
    gPool2p12_pool12Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0377 : BasePool := (.node gPool2p12_pool12Part0373
    gPool2p12_pool12Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0378 : BasePool := (.node gPool2p12_pool12Part0370
    gPool2p12_pool12Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0379 : BasePool := (.node gPool2p12_pool12Part0363
    gPool2p12_pool12Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0380 : BasePool := (.node gPool2p12_pool12Part0348
    gPool2p12_pool12Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0381 : BasePool := (.node gPool2p12_pool12Part0317
    gPool2p12_pool12Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0382 : BasePool := (.leaf ⟨((2835, 2910, 4230), (642,
    -4995,
    3006), (5094, -990, -2733)), 0, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0383 : BasePool := (.leaf ⟨((2259, 4410, -3138), (-2790,
    -1965, -4770), (-4638, 3330, 1341)), 0, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0384 : BasePool := (.node gPool2p12_pool12Part0382
    gPool2p12_pool12Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0385 : BasePool := (.leaf ⟨((3267, 4050, 2706), (3906,
    -4125, 1458), (2910, 990, -4995)), 0, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0386 : BasePool := (.leaf ⟨((-2205, -2910, -4590),
    (-5406,
    1683, 1530), (558, 4806, -3315)), 0, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0387 : BasePool := (.node gPool2p12_pool12Part0385
    gPool2p12_pool12Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0388 : BasePool := (.node gPool2p12_pool12Part0384
    gPool2p12_pool12Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0389 : BasePool := (.leaf ⟨((-5373, 1314, -1950), (-1710,
    1155, 5490), (1614, 5598, -675)), 0, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0390 : BasePool := (.leaf ⟨((5715, -270, -1290), (1314,
    723,
    5670), (-102, -5814, 765)), 0, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0391 : BasePool := (.node gPool2p12_pool12Part0389
    gPool2p12_pool12Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0392 : BasePool := (.leaf ⟨((3213, 3366, -3570), (-3690,
    -1155, -4410), (-3234, 4662, 1485)), 0, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0393 : BasePool := (.leaf ⟨((-3213, -4866, -630), (3570,
    -2835, 3690), (-3366, 1638, 4515)), 0, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0394 : BasePool := (.node gPool2p12_pool12Part0392
    gPool2p12_pool12Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0395 : BasePool := (.node gPool2p12_pool12Part0391
    gPool2p12_pool12Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0396 : BasePool := (.node gPool2p12_pool12Part0388
    gPool2p12_pool12Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0397 : BasePool := (.leaf ⟨((2205, 5346, 978), (4590,
    -2397,
    2754), (2910, -270, -5085)), 0,
    5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0398 : BasePool := (.leaf ⟨((-765, 654, -5778), (-3570,
    -4653, -54), (-4590, 3510, 1005)), 0, 5, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0399 : BasePool := (.node gPool2p12_pool12Part0397
    gPool2p12_pool12Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0400 : BasePool := (.leaf ⟨((-765, -5178, -2646), (-5610,
    -45, 1710), (-1530, 2754, -4947)), 0, 6,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0401 : BasePool := (.leaf ⟨((-665, 4060, 4180), (5620,
    -665,
    1540), (1540, 4180, -3815)), 1, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0402 : BasePool := (.node gPool2p12_pool12Part0400
    gPool2p12_pool12Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0403 : BasePool := (.node gPool2p12_pool12Part0399
    gPool2p12_pool12Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0404 : BasePool := (.leaf ⟨((4385, 3560, 1580), (-3880,
    3785, 2240), (340, -2720, 5185)), 1, 0, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0405 : BasePool := (.leaf ⟨((4415, -2380, 3040), (2740,
    5185, 80), (-2720, 1360, 5015)), 2, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0406 : BasePool := (.node gPool2p12_pool12Part0404
    gPool2p12_pool12Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0407 : BasePool := (.leaf ⟨((-3425, -4700, -760), (100,
    865,
    -5800), (4760, -3400, -425)), 2, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0408 : BasePool := (.leaf ⟨((-2975, 1240, -4900), (4760,
    -1225, -3200), (-1700, -5600, -385)), 2, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0409 : BasePool := (.node gPool2p12_pool12Part0407
    gPool2p12_pool12Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0410 : BasePool := (.node gPool2p12_pool12Part0406
    gPool2p12_pool12Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0411 : BasePool := (.node gPool2p12_pool12Part0403
    gPool2p12_pool12Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0412 : BasePool := (.node gPool2p12_pool12Part0396
    gPool2p12_pool12Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0413 : BasePool := (.leaf ⟨((-2975, 1700, -4760), (-1700,
    4865, 2800), (4760, 2800,
    -1975)), 3, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0414 : BasePool := (.leaf ⟨((4375, 2240, 3200), (2240,
    -5375, 700), (3200, 700, -4865)),
    4, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0415 : BasePool := (.node gPool2p12_pool12Part0413
    gPool2p12_pool12Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0416 : BasePool := (.leaf ⟨((4415, -560, 3820), (80,
    5815,
    760), (-3860, -520, 4385)), 4, 0,
    9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0417 : BasePool := (.leaf ⟨((-535, -80, -5840), (-3440,
    -4735, 380), (-4720, 3460, 385)), 4, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0418 : BasePool := (.node gPool2p12_pool12Part0416
    gPool2p12_pool12Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0419 : BasePool := (.node gPool2p12_pool12Part0415
    gPool2p12_pool12Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0420 : BasePool := (.leaf ⟨((-3745, 1240, -4340), (1240,
    5705, 560), (4340, -560, -3905)), 4, 0,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0421 : BasePool := (.leaf ⟨((-1059, -1062, -5670), (5562,
    1341, -1290), (1530, -5610, 765)), 0, 1, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0422 : BasePool := (.node gPool2p12_pool12Part0420
    gPool2p12_pool12Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0423 : BasePool := (.leaf ⟨((3987, 3666, -2250), (1950,
    -4275, -3510), (-3834, 1638, -4125)), 0, 1,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0424 : BasePool := (.leaf ⟨((-4947, 2754, 1530), (-3150,
    -4275, -2490), (-54, -2922, 5085)), 0, 1, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0425 : BasePool := (.node gPool2p12_pool12Part0423
    gPool2p12_pool12Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0426 : BasePool := (.node gPool2p12_pool12Part0422
    gPool2p12_pool12Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0427 : BasePool := (.node gPool2p12_pool12Part0419
    gPool2p12_pool12Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0428 : BasePool := (.leaf ⟨((-3315, 1530, -4590), (2214,
    5427, 210), (4302, -1614,
    -3645)), 0, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0429 : BasePool := (.leaf ⟨((4125, -2250, 3510), (3834,
    3987, -1950), (-1638, 3666,
    4275)), 0, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0430 : BasePool := (.node gPool2p12_pool12Part0428
    gPool2p12_pool12Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0431 : BasePool := (.leaf ⟨((3747, 3546, -2790), (4410,
    -3645, 1290), (-954,
    -2922, -4995)), 0, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0432 : BasePool := (.leaf ⟨((-5757, -1026, 450), (-450,
    4275, 3990), (-1026, 3882,
    -4275)), 0, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0433 : BasePool := (.node gPool2p12_pool12Part0431
    gPool2p12_pool12Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0434 : BasePool := (.node gPool2p12_pool12Part0430
    gPool2p12_pool12Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0435 : BasePool := (.leaf ⟨((-4131, -4158, 210), (-2142,
    1869, -5130),
    (3570, -3690, -2835)), 0, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0436 : BasePool := (.leaf ⟨((-2205, -4590, 2910), (558,
    -3315, -4806),
    (5406, -1530, 1683)), 0, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0437 : BasePool := (.node gPool2p12_pool12Part0435
    gPool2p12_pool12Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0438 : BasePool := (.leaf ⟨((4995, -2790, -1290), (2538,
    2355, 4734),
    (-1734, -4590, 3213)), 0, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0439 : BasePool := (.leaf ⟨((-4275, -3990, 450), (102,
    -765,
    -5814), (4014,
    -4230, 627)), 0, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0440 : BasePool := (.node gPool2p12_pool12Part0438
    gPool2p12_pool12Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0441 : BasePool := (.node gPool2p12_pool12Part0437
    gPool2p12_pool12Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0442 : BasePool := (.node gPool2p12_pool12Part0434
    gPool2p12_pool12Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0443 : BasePool := (.node gPool2p12_pool12Part0427
    gPool2p12_pool12Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0444 : BasePool := (.node gPool2p12_pool12Part0412
    gPool2p12_pool12Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0445 : BasePool := (.leaf ⟨((2403, -2250,
    4854), (2646, -4125, -3222), (4650, 3510, -675)), 0, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0446 : BasePool := (.leaf ⟨((-5325, 990, 2250),
    (2142, -765, 5406), (1206, 5730, 333)), 0, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0447 : BasePool := (.node gPool2p12_pool12Part0445
    gPool2p12_pool12Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0448 : BasePool := (.leaf ⟨((-4995, -2910, 990),
    (642, -2835, -5094), (3006, -4230, 2733)), 0, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0449 : BasePool := (.leaf ⟨((2397, 270, 5346), (2754,
    -5085, -978), (4590, 2910, -2205)), 0, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0450 : BasePool := (.node gPool2p12_pool12Part0448
    gPool2p12_pool12Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0451 : BasePool := (.node gPool2p12_pool12Part0447
    gPool2p12_pool12Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0452 : BasePool := (.leaf ⟨((3213, -1290,
    4734), (1734, -4995, -2538), (4590, 2790, -2355)), 0, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0453 : BasePool := (.leaf ⟨((2355, 5310, 810),
    (1998, -45, -5514), (-4986, 2490, -1827)), 0, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0454 : BasePool := (.node gPool2p12_pool12Part0452
    gPool2p12_pool12Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0455 : BasePool := (.leaf ⟨((4653, 3510, -654),
    (-54, -1005, -5778), (-3570, 4590, -765)), 0, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0456 : BasePool := (.leaf ⟨((4125, 3510, 2250), (-1638,
    4275, -3666), (-3834, 1950, 3987)), 0, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0457 : BasePool := (.node gPool2p12_pool12Part0455
    gPool2p12_pool12Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0458 : BasePool := (.node gPool2p12_pool12Part0454
    gPool2p12_pool12Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0459 : BasePool := (.node gPool2p12_pool12Part0451
    gPool2p12_pool12Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0460 : BasePool := (.leaf ⟨((-3069,
    -3510, -3558), (-1530, -3315, 4590), (-4758, 3330, 819)), 0, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0461 : BasePool := (.leaf ⟨((2349, 5070,
    -1782), (-2910, 2835, 4230), (4518, -810, 3651)), 0, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0462 : BasePool := (.node gPool2p12_pool12Part0460
    gPool2p12_pool12Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0463 : BasePool := (.leaf ⟨((-2397,
    -4590, -2754), (-5346, 2205, 978), (270, 2910, -5085)), 0, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0464 : BasePool := (.leaf ⟨((-3315, 3510,
    -3330), (3978, 4275, 546), (2754, -1950, -4797)), 0, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0465 : BasePool := (.node gPool2p12_pool12Part0463
    gPool2p12_pool12Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0466 : BasePool := (.node gPool2p12_pool12Part0462
    gPool2p12_pool12Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0467 : BasePool := (.leaf ⟨((-5661, 810, -1302), (1530,
    3315, -4590), (102, -4770, -3411)), 0, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0468 : BasePool := (.leaf ⟨((-4947, 1710, 2646), (2754,
    -45,
    5178), (1530, 5610, -765)), 0, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0469 : BasePool := (.node gPool2p12_pool12Part0467
    gPool2p12_pool12Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0470 : BasePool := (.leaf ⟨((5085, -1530, 2490), (-54,
    4947,
    3150), (-2922, -2754, 4275)), 0, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0471 : BasePool := (.leaf ⟨((3315,
    1530, 4590), (-4806, 1683, 2910), (-558, -5406, 2205)), 0, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0472 : BasePool := (.node gPool2p12_pool12Part0470
    gPool2p12_pool12Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0473 : BasePool := (.node gPool2p12_pool12Part0469
    gPool2p12_pool12Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0474 : BasePool := (.node gPool2p12_pool12Part0466
    gPool2p12_pool12Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0475 : BasePool := (.node gPool2p12_pool12Part0459
    gPool2p12_pool12Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0476 : BasePool := (.leaf ⟨((-5043, 2574, 1530), (-990,
    1395, -5610), (-2826, -5082, -765)), 0, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0477 : BasePool := (.leaf ⟨((-3645, 210, -4590), (-1614,
    5427, 1530), (4302, 2214, -3315)), 0, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0478 : BasePool := (.node gPool2p12_pool12Part0476
    gPool2p12_pool12Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0479 : BasePool := (.leaf ⟨((5283, -2394, 870), (-2250,
    -5325, -990), (1194, 558, -5715)), 0, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0480 : BasePool := (.leaf ⟨((2259, 4638, 2790), (-3138,
    -1341, 4770), (4410, -3330, 1965)), 0, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0481 : BasePool := (.node gPool2p12_pool12Part0479
    gPool2p12_pool12Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0482 : BasePool := (.node gPool2p12_pool12Part0478
    gPool2p12_pool12Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0483 : BasePool := (.leaf ⟨((-5085, -870, 2790), (-2166,
    -2637, -4770), (1962, -5166, 1965)), 0, 4, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0484 : BasePool := (.leaf ⟨((5229, -2322, 1290), (-2322,
    -5379, -270), (1290, -270, -5715)), 0, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0485 : BasePool := (.node gPool2p12_pool12Part0483
    gPool2p12_pool12Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0486 : BasePool := (.leaf ⟨((5085, 270, 2910), (-2754,
    2397,
    4590), (-978, -5346, 2205)), 0, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0487 : BasePool := (.leaf ⟨((-1155, -1710, -5490), (1314,
    5373, -1950), (5598, -1614, -675)), 0, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0488 : BasePool := (.node gPool2p12_pool12Part0486
    gPool2p12_pool12Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0489 : BasePool := (.node gPool2p12_pool12Part0485
    gPool2p12_pool12Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0490 : BasePool := (.node gPool2p12_pool12Part0482
    gPool2p12_pool12Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0491 : BasePool := (.leaf ⟨((4029, 3978, -1530), (-3222,
    4221, 2490), (2790, -870, 5085)),
    0, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0492 : BasePool := (.leaf ⟨((4275, -1638, 3666), (3510,
    4125, -2250), (-1950, 3834, 3987)), 0, 5,
    5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0493 : BasePool := (.node gPool2p12_pool12Part0491
    gPool2p12_pool12Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0494 : BasePool := (.leaf ⟨((-4125, -1458, 3906), (990,
    4995, 2910), (-4050, 2706, -3267)), 0, 5,
    6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0495 : BasePool := (.leaf ⟨((4275, 3666, 1638), (1950,
    -3987, 3834), (3510, -2250, -4125)), 0, 5, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0496 : BasePool := (.node gPool2p12_pool12Part0494
    gPool2p12_pool12Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0497 : BasePool := (.node gPool2p12_pool12Part0493
    gPool2p12_pool12Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0498 : BasePool := (.leaf ⟨((-4995, 954, 2922), (2790,
    3747,
    3546), (-1290, 4410, -3645)),
    0, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0499 : BasePool := (.leaf ⟨((4515, -630, -3690), (-630,
    5571, -1722), (3690, 1722, 4221)), 0, 5, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0500 : BasePool := (.node gPool2p12_pool12Part0498
    gPool2p12_pool12Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0501 : BasePool := (.leaf ⟨((-1005, -5562, -1566),
    (-3510,
    -675, 4650), (-4590, 1734, -3213)), 0, 5,
    9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0502 : BasePool := (.leaf ⟨((5085, 2910, -270), (2370,
    -3789, 3798), (1710, -3402, -4461)), 0, 5, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0503 : BasePool := (.node gPool2p12_pool12Part0501
    gPool2p12_pool12Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0504 : BasePool := (.node gPool2p12_pool12Part0500
    gPool2p12_pool12Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0505 : BasePool := (.node gPool2p12_pool12Part0497
    gPool2p12_pool12Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0506 : BasePool := (.node gPool2p12_pool12Part0490
    gPool2p12_pool12Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0507 : BasePool := (.node gPool2p12_pool12Part0475
    gPool2p12_pool12Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0508 : BasePool := (.node gPool2p12_pool12Part0444
    gPool2p12_pool12Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0509 : BasePool := (.node gPool2p12_pool12Part0381
    gPool2p12_pool12Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p12_pool12Part0510 : BasePool := (.node gPool2p12_pool12Part0254
    gPool2p12_pool12Part0509)

/-- Generated certificate root. -/
noncomputable def pool12 : BasePool := gPool2p12_pool12Part0510

theorem pool12_ok : poolValid 17 23 dirs17 dirs23 pool12 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
