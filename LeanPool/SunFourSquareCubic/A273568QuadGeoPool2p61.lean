/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p61 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool61` for the quad geo pool2p61 case. -/
noncomputable abbrev gPool2p61_pool61_part_0000 : BasePool := (.leaf ⟨((4735, -2368, -2524), (80,
    4351, -3932), (3460, 3140, 3545)), 4, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0001 : BasePool := (.leaf ⟨((-2615, -5240, -320), (136,
    -425,
    5848), (-5248, 2600, 311)), 1, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0002 : BasePool := (.node gPool2p61_pool61_part_0000
    gPool2p61_pool61_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0003 : BasePool := (.leaf ⟨((5287, -2060, -1484), (2380,
    5215,
    1240), (884, -1720, 5537)), 1, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0004 : BasePool := (.leaf ⟨((-4961, 952, -2980), (3080,
    2465, -4340),
    (548, -5236, -2585)), 2, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0005 : BasePool := (.node gPool2p61_pool61_part_0003
    gPool2p61_pool61_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0006 : BasePool := (.node gPool2p61_pool61_part_0002
    gPool2p61_pool61_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0007 : BasePool := (.leaf ⟨((1481, -4792, 3040), (1720,
    -2615, -4960), (5408, 2144, 745)), 2, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0008 : BasePool := (.leaf ⟨((-5705, -1328, 296), (560,
    -1129,
    5728), (-1240, 5600, 1225)), 2, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0009 : BasePool := (.node gPool2p61_pool61_part_0007
    gPool2p61_pool61_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0010 : BasePool := (.leaf ⟨((-5705, -1240, 560), (-296,
    -1225,
    -5728), (1328, -5600, 1129)), 4, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0011 : BasePool := (.leaf ⟨((3647, 940, -4496), (4340,
    -2585, 2980),
    (-1504, -5180, -2303)), 4, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0012 : BasePool := (.node gPool2p61_pool61_part_0010
    gPool2p61_pool61_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0013 : BasePool := (.node gPool2p61_pool61_part_0009
    gPool2p61_pool61_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0014 : BasePool := (.node gPool2p61_pool61_part_0006
    gPool2p61_pool61_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0015 : BasePool := (.leaf ⟨((-5407, -1880, 1276),
    (-1480, 415, -5660), (1724, -5540, -857)), 4, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0016 : BasePool := (.leaf ⟨((2335, -3460, 4120),
    (-3196, -4505, -1972), (4328, -1460, -3679)), 3, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0017 : BasePool := (.node gPool2p61_pool61_part_0015
    gPool2p61_pool61_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0018 : BasePool := (.leaf ⟨((2615, 136,
    5248), (5240, -425, -2600), (320, 5848, -311)), 4, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0019 : BasePool := (.leaf ⟨((2665, -4720, 2240),
    (4720, 1097, -3304), (2240, 3304, 4297)), 4, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0020 : BasePool := (.node gPool2p61_pool61_part_0018
    gPool2p61_pool61_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0021 : BasePool := (.node gPool2p61_pool61_part_0017
    gPool2p61_pool61_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0022 : BasePool := (.leaf ⟨((-4265,
    1720, 3640), (3560, -865, 4580), (1880, 5540, -415)), 1, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0023 : BasePool := (.leaf ⟨((-2431, 2492,
    4720), (-3740, 2905, -3460), (-3808, -4444, 385)), 2, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0024 : BasePool := (.node gPool2p61_pool61_part_0022
    gPool2p61_pool61_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0025 : BasePool := (.leaf ⟨((-833,
    5356, 2240), (-5644, -217, -1580), (-1360, -2380, 5185)), 2, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0026 : BasePool := (.leaf ⟨((-1921,
    1360, 5372), (128, 5695, -1396), (-5540, -340, -1895)), 3, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0027 : BasePool := (.node gPool2p61_pool61_part_0025
    gPool2p61_pool61_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0028 : BasePool := (.node gPool2p61_pool61_part_0024
    gPool2p61_pool61_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0029 : BasePool := (.node gPool2p61_pool61_part_0021
    gPool2p61_pool61_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0030 : BasePool := (.node gPool2p61_pool61_part_0014
    gPool2p61_pool61_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0031 : BasePool := (.leaf ⟨((3745, 4340, 1240), (-1612,
    2791, -4900), (-4216, 2788, 2975)), 3, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0032 : BasePool := (.leaf ⟨((2497, -1396, -5120), (-5204,
    -1753, -2060), (-1040, 5420, -1985)), 3, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0033 : BasePool := (.node gPool2p61_pool61_part_0031
    gPool2p61_pool61_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0034 : BasePool := (.leaf ⟨((-4865, -1360, -2980), (-224,
    -5185, 2732), (-3268, 2380, 4249)), 4, 3, 2,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0035 : BasePool := (.leaf ⟨((2879, 1228, -4960), (620,
    -5735, -1060), (-5072, -4, -2945)), 3, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0036 : BasePool := (.node gPool2p61_pool61_part_0034
    gPool2p61_pool61_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0037 : BasePool := (.node gPool2p61_pool61_part_0033
    gPool2p61_pool61_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0038 : BasePool := (.leaf ⟨((-385, -5840, -380), (-64,
    385,
    -5852), (5852, -380, -89)), 4, 2, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0039 : BasePool := (.leaf ⟨((1921, -2720, -4828), (-1328,
    4735, -3196), (5380, 2140, 935)), 2, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0040 : BasePool := (.node gPool2p61_pool61_part_0038
    gPool2p61_pool61_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0041 : BasePool := (.leaf ⟨((535, 80, -5840), (-1712,
    5609,
    -80), (5584, 1712, 535)), 3, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0042 : BasePool := (.leaf ⟨((-385, -380, 5840), (5852,
    -89,
    380), (64, 5852, 385)), 3, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0043 : BasePool := (.node gPool2p61_pool61_part_0041
    gPool2p61_pool61_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0044 : BasePool := (.node gPool2p61_pool61_part_0040
    gPool2p61_pool61_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0045 : BasePool := (.node gPool2p61_pool61_part_0037
    gPool2p61_pool61_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0046 : BasePool := (.leaf ⟨((863, -4280, -3916), (-4120,
    2335, -3460), (4084, 3260, -2663)), 3, 2, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0047 : BasePool := (.leaf ⟨((1705, 3944, -3992), (-4840,
    3145, 1040), (2840, 2992, 4169)), 3, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0048 : BasePool := (.node gPool2p61_pool61_part_0046
    gPool2p61_pool61_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0049 : BasePool := (.leaf ⟨((5855, -40, -340), (-296,
    2335,
    -5372), (172, 5380, 2329)), 1, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0050 : BasePool := (.leaf ⟨((1535, -4480, -3460), (3248,
    -2239, 4340), (-4636, -3052, 1895)), 1, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0051 : BasePool := (.node gPool2p61_pool61_part_0049
    gPool2p61_pool61_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0052 : BasePool := (.node gPool2p61_pool61_part_0048
    gPool2p61_pool61_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0053 : BasePool := (.leaf ⟨((3425, 4216, -2212), (-4760,
    2975, -1700), (-100, 2788, 5159)), 3, 5,
    3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0054 : BasePool := (.leaf ⟨((-1831, 5500, 892), (-4708,
    -1025, -3344), (-2980, -1760, 4735)), 4, 2, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0055 : BasePool := (.node gPool2p61_pool61_part_0053
    gPool2p61_pool61_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0056 : BasePool := (.leaf ⟨((479, 3880, 4372), (-872,
    4385,
    -3796), (-5780, -340, 935)), 4, 2, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0057 : BasePool := (.leaf ⟨((-3647, -3904, 2420), (1904,
    -4097, -3740), (4180, -1540, 3815)), 4, 4, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0058 : BasePool := (.node gPool2p61_pool61_part_0056
    gPool2p61_pool61_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0059 : BasePool := (.node gPool2p61_pool61_part_0055
    gPool2p61_pool61_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0060 : BasePool := (.node gPool2p61_pool61_part_0052
    gPool2p61_pool61_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0061 : BasePool := (.node gPool2p61_pool61_part_0045
    gPool2p61_pool61_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0062 : BasePool := (.node gPool2p61_pool61_part_0030
    gPool2p61_pool61_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0063 : BasePool := (.leaf ⟨((4135, -1820, 3740), (700,
    5503,
    1904),
    (-4100, -896, 4097)), 2, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0064 : BasePool := (.leaf ⟨((-1535, 5456, 1508), (-1760,
    1025, -5500),
    (-5380, -1892, 1369)), 4, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0065 : BasePool := (.node gPool2p61_pool61_part_0063
    gPool2p61_pool61_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0066 : BasePool := (.leaf ⟨((1025, 5764, 352), (3740,
    -935,
    4420),
    (4400, -548, -3839)), 4, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0067 : BasePool := (.leaf ⟨((3943, -4340, 124), (4340,
    3935,
    -280), (124,
    280, 5857)), 1, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0068 : BasePool := (.node gPool2p61_pool61_part_0066
    gPool2p61_pool61_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0069 : BasePool := (.node gPool2p61_pool61_part_0065
    gPool2p61_pool61_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0070 : BasePool := (.leaf ⟨((289, -5848, 340), (-3560,
    95,
    4660),
    (-4652, -436, -3545)), 3, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0071 : BasePool := (.leaf ⟨((-4505, 340, -3740), (-236,
    -5855, -248),
    (-3748, -40, 4511)), 1, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0072 : BasePool := (.node gPool2p61_pool61_part_0070
    gPool2p61_pool61_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0073 : BasePool := (.leaf ⟨((4135, 2860, -3020), (4084,
    -1985, 3712),
    (788, -4720, -3391)), 1, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0074 : BasePool := (.leaf ⟨((5215, -1496, -2228), (1240,
    -2975, 4900),
    (-2380, -4828, -2329)), 1, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0075 : BasePool := (.node gPool2p61_pool61_part_0073
    gPool2p61_pool61_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0076 : BasePool := (.node gPool2p61_pool61_part_0072
    gPool2p61_pool61_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0077 : BasePool := (.node gPool2p61_pool61_part_0069
    gPool2p61_pool61_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0078 : BasePool := (.leaf ⟨((-1055, -5372, 2104),
    (-3140, 2329, 4372), (-4840, -340, -3295)), 1, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0079 : BasePool := (.leaf ⟨((4385, 3560, 1580), (-2600,
    4447, -2804), (-2900, 1396, 4903)), 1, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0080 : BasePool := (.node gPool2p61_pool61_part_0078
    gPool2p61_pool61_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0081 : BasePool := (.leaf ⟨((-5815, 80, 760), (-752,
    439, -5800), (-136, -5848, -425)), 2, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0082 : BasePool := (.leaf ⟨((-4993, 80, 3076), (1760,
    -4735,
    2980), (2524, 3460, 4007)), 2, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0083 : BasePool := (.node gPool2p61_pool61_part_0081
    gPool2p61_pool61_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0084 : BasePool := (.node gPool2p61_pool61_part_0080
    gPool2p61_pool61_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0085 : BasePool := (.leaf ⟨((-5351, 1468, -1900),
    (-1220, 2335, 5240), (2068, 5176, -1825)), 2, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0086 : BasePool := (.leaf ⟨((-385, -4444, 3808), (-3460,
    -2905, -3740), (4720, -2492, -2431)), 2, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0087 : BasePool := (.node gPool2p61_pool61_part_0085
    gPool2p61_pool61_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0088 : BasePool := (.leaf ⟨((2945, -4, -5072), (-1060,
    5735, -620), (4960, 1228, 2879)), 2, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0089 : BasePool := (.leaf ⟨((95, 5848, -436), (3560, 289,
    4652),
    (4660, -340, -3545)), 3, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0090 : BasePool := (.node gPool2p61_pool61_part_0088
    gPool2p61_pool61_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0091 : BasePool := (.node gPool2p61_pool61_part_0087
    gPool2p61_pool61_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0092 : BasePool := (.node gPool2p61_pool61_part_0084
    gPool2p61_pool61_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0093 : BasePool := (.node gPool2p61_pool61_part_0077
    gPool2p61_pool61_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0094 : BasePool := (.leaf ⟨((-5785, -620,
    740), (-940, 2593, -5176), (220, -5224, -2657)), 3, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0095 : BasePool := (.leaf ⟨((-2335, -1220, 5240),
    (-5380, 487, -2284), (40, -5716, -1313)), 3, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0096 : BasePool := (.node gPool2p61_pool61_part_0094
    gPool2p61_pool61_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0097 : BasePool := (.leaf ⟨((-4385, -1684, -3512),
    (-3860, 2585, 3580), (520, 4988, -3041)), 3, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0098 : BasePool := (.leaf ⟨((-4327, -3836, -980), (-3164,
    4223, -2560), (2380, -1360, -5185)), 4, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0099 : BasePool := (.node gPool2p61_pool61_part_0097
    gPool2p61_pool61_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0100 : BasePool := (.node gPool2p61_pool61_part_0096
    gPool2p61_pool61_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0101 : BasePool := (.leaf ⟨((2719, 5192, -220),
    (-2200, 1375, 5260), (4708, -2356, 2585)), 4, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0102 : BasePool := (.leaf ⟨((-4865, -2980, -1360),
    (3268, -4249, -2380), (224, -2732, 5185)), 4, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0103 : BasePool := (.node gPool2p61_pool61_part_0101
    gPool2p61_pool61_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0104 : BasePool := (.leaf ⟨((5479, -1972, -700),
    (-1580, -5185, 2240), (-1372, -1904, -5375)), 4, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0105 : BasePool := (.leaf ⟨((-4825, -3164, -1052),
    (3260, -4865, -320), (-700, -848, 5761)), 4, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0106 : BasePool := (.node gPool2p61_pool61_part_0104
    gPool2p61_pool61_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0107 : BasePool := (.node gPool2p61_pool61_part_0103
    gPool2p61_pool61_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0108 : BasePool := (.node gPool2p61_pool61_part_0100
    gPool2p61_pool61_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0109 : BasePool := (.leaf ⟨((985,
    452, -5764), (3580, -4639, 248), (-4540, -3560, -1055)), 4, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0110 : BasePool := (.leaf ⟨((-5715, -990,
    -870), (-990, 669, 5742), (-870, 5742, -819)), 0, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0111 : BasePool := (.node gPool2p61_pool61_part_0109
    gPool2p61_pool61_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0112 : BasePool := (.leaf ⟨((-5407, 1880,
    -1276), (1480, 415, -5660), (-1724, -5540, -857)), 1, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0113 : BasePool := (.leaf ⟨((3895, 88, 4384),
    (-3160, -4009, 2888), (3040, -4280, -2615)), 1, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0114 : BasePool := (.node gPool2p61_pool61_part_0112
    gPool2p61_pool61_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0115 : BasePool := (.node gPool2p61_pool61_part_0111
    gPool2p61_pool61_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0116 : BasePool := (.leaf ⟨((2615,
    -4000, 3400), (-3040, 1943, 4624), (-4280, -3824, -1207)), 2, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0117 : BasePool := (.leaf ⟨((2465, 5236,
    -952), (140, 985, 5780), (5320, -2452, 289)), 3, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0118 : BasePool := (.node gPool2p61_pool61_part_0116
    gPool2p61_pool61_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0119 : BasePool := (.leaf ⟨((2615, 4000,
    -3400), (3040, 1943, 4624), (4280, -3824, -1207)), 3, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0120 : BasePool := (.leaf ⟨((737, -3784, 4420),
    (2216, -3937, -3740), (5380, 2140, 935)), 2, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0121 : BasePool := (.node gPool2p61_pool61_part_0119
    gPool2p61_pool61_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0122 : BasePool := (.node gPool2p61_pool61_part_0118
    gPool2p61_pool61_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0123 : BasePool := (.node gPool2p61_pool61_part_0115
    gPool2p61_pool61_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0124 : BasePool := (.node gPool2p61_pool61_part_0108
    gPool2p61_pool61_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0125 : BasePool := (.node gPool2p61_pool61_part_0093
    gPool2p61_pool61_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0126 : BasePool := (.node gPool2p61_pool61_part_0062
    gPool2p61_pool61_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0127 : BasePool := (.leaf ⟨((-2335, 1220, -5240), (5380,
    487, -2284), (-40, -5716, -1313)), 2, 5,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0128 : BasePool := (.leaf ⟨((4895, 3196, -472), (-3140,
    4505, -2060), (-760, 1972, 5471)), 3, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0129 : BasePool := (.node gPool2p61_pool61_part_0127
    gPool2p61_pool61_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0130 : BasePool := (.leaf ⟨((-5325, -2142, -1206), (-990,
    -765, 5730), (-2250, 5406, 333)), 0, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0131 : BasePool := (.leaf ⟨((-1855, -2416, 5012), (-3040,
    4865, 1220), (-4660, -2212, -2791)), 1, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0132 : BasePool := (.node gPool2p61_pool61_part_0130
    gPool2p61_pool61_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0133 : BasePool := (.node gPool2p61_pool61_part_0129
    gPool2p61_pool61_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0134 : BasePool := (.leaf ⟨((-3145, -2992, 3944), (-1040,
    -4169, -3992), (4840, -2840, 1705)), 1,
    5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0135 : BasePool := (.leaf ⟨((-1753, -5204, 2060), (-1396,
    2497, 5120), (-5420, 1040, -1985)), 3, 1,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0136 : BasePool := (.node gPool2p61_pool61_part_0134
    gPool2p61_pool61_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0137 : BasePool := (.leaf ⟨((-3689, 3248, -3200), (-1360,
    3145, 4760), (4352, 3736, -1225)), 3,
    1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0138 : BasePool := (.leaf ⟨((-3213, -1734, 4590), (-1290,
    -4995, -2790), (4734, -2538, 2355)), 0, 1,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0139 : BasePool := (.node gPool2p61_pool61_part_0137
    gPool2p61_pool61_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0140 : BasePool := (.node gPool2p61_pool61_part_0136
    gPool2p61_pool61_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0141 : BasePool := (.node gPool2p61_pool61_part_0133
    gPool2p61_pool61_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0142 : BasePool := (.leaf ⟨((1985, 5492, -544), (-5420,
    1831, -1292), (-1040,
    940, 5695)), 1, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0143 : BasePool := (.leaf ⟨((-745, -3040, 4960), (5408,
    1481, 1720), (-2144, 4792,
    2615)), 2, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0144 : BasePool := (.node gPool2p61_pool61_part_0142
    gPool2p61_pool61_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0145 : BasePool := (.leaf ⟨((-407, -560, 5824), (560,
    -5815,
    -520), (5824, 520,
    457)), 1, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0146 : BasePool := (.leaf ⟨((5023, -2936, -740), (-536,
    -2273, 5380), (-2980, -4540,
    -2215)), 1, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0147 : BasePool := (.node gPool2p61_pool61_part_0145
    gPool2p61_pool61_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0148 : BasePool := (.node gPool2p61_pool61_part_0144
    gPool2p61_pool61_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0149 : BasePool := (.leaf ⟨((-3521, -2128, -4180), (3040,
    2945, -4060),
    (3572, -4604, -665)), 4, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0150 : BasePool := (.leaf ⟨((-767, -2756, -5120), (-1244,
    -4967, 2860),
    (-5680, 1460, 65)), 1, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0151 : BasePool := (.node gPool2p61_pool61_part_0149
    gPool2p61_pool61_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0152 : BasePool := (.leaf ⟨((1207, 5176, -2480), (5576,
    -457, 1760),
    (1360, -2720, -5015)), 1, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0153 : BasePool := (.leaf ⟨((-1207, 3824, 4280), (4624,
    -1943, 3040), (3400,
    4000, -2615)), 1, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0154 : BasePool := (.node gPool2p61_pool61_part_0152
    gPool2p61_pool61_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0155 : BasePool := (.node gPool2p61_pool61_part_0151
    gPool2p61_pool61_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0156 : BasePool := (.node gPool2p61_pool61_part_0148
    gPool2p61_pool61_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0157 : BasePool := (.node gPool2p61_pool61_part_0141
    gPool2p61_pool61_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0158 : BasePool := (.leaf ⟨((2329, 2380, 4828),
    (2228, -5215, 1496), (4900, 1240, -2975)), 1, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0159 : BasePool := (.leaf ⟨((-665, -5780, -740), (-3052,
    -289, 5000), (-4964, 952, -2975)), 1, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0160 : BasePool := (.node gPool2p61_pool61_part_0158
    gPool2p61_pool61_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0161 : BasePool := (.leaf ⟨((-2777, 1636, 4900), (-3836,
    3073, -3200), (-3460, -4720, -385)), 1, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0162 : BasePool := (.leaf ⟨((-1855, -916, -5488), (-4660,
    -2905, 2060), (-3040, 5012, 191)), 1, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0163 : BasePool := (.node gPool2p61_pool61_part_0161
    gPool2p61_pool61_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0164 : BasePool := (.node gPool2p61_pool61_part_0160
    gPool2p61_pool61_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0165 : BasePool := (.leaf ⟨((1559, -5488,
    1360), (-2800, -1975, -4760), (4912, 616, -3145)), 2, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0166 : BasePool := (.leaf ⟨((935, 5780, 340),
    (-4372, 479, 3880), (3796, -872, 4385)), 2, 1, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0167 : BasePool := (.node gPool2p61_pool61_part_0165
    gPool2p61_pool61_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0168 : BasePool := (.leaf ⟨((89, -5548, 1900),
    (-1900, -1825, -5240), (5548, -536, -1825)), 2, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0169 : BasePool := (.leaf ⟨((-2335, -5380, 40), (5372,
    -2329, 340), (-296, 172, 5855)), 2, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0170 : BasePool := (.node gPool2p61_pool61_part_0168
    gPool2p61_pool61_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0171 : BasePool := (.node gPool2p61_pool61_part_0167
    gPool2p61_pool61_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0172 : BasePool := (.node gPool2p61_pool61_part_0164
    gPool2p61_pool61_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0173 : BasePool := (.leaf ⟨((-4993,
    -2800, 1276), (-3040, 4865, -1220), (-476, -1700, -5593)), 2, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0174 : BasePool := (.leaf ⟨((-257,
    -5840, 476), (5600, -385, -1700), (1724, 380, 5593)), 2, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0175 : BasePool := (.node gPool2p61_pool61_part_0173
    gPool2p61_pool61_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0176 : BasePool := (.leaf ⟨((-3127,
    4736, 1480), (-4736, -2327, -2560), (-1480, -2560, 5065)), 2, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0177 : BasePool := (.leaf ⟨((-2615,
    4792, 2144), (1720, -1481, 5408), (4960, 3040, -745)), 2, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0178 : BasePool := (.node gPool2p61_pool61_part_0176
    gPool2p61_pool61_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0179 : BasePool := (.node gPool2p61_pool61_part_0175
    gPool2p61_pool61_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0180 : BasePool := (.leaf ⟨((-457, -5576, -1760), (-5176,
    1207, -2480), (2720, 1360, -5015)), 4, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0181 : BasePool := (.leaf ⟨((-5351, -2068, 1220), (1900,
    -1825, 5240), (-1468, 5176, 2335)), 4, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0182 : BasePool := (.node gPool2p61_pool61_part_0180
    gPool2p61_pool61_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0183 : BasePool := (.leaf ⟨((4033, 4256, 140), (-4144,
    3967,
    -1220), (-980, 740, 5735)), 4, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0184 : BasePool := (.leaf ⟨((-5695, -1292, 544), (-940,
    1831, -5492), (1040, -5420, -1985)), 4, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0185 : BasePool := (.node gPool2p61_pool61_part_0183
    gPool2p61_pool61_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0186 : BasePool := (.node gPool2p61_pool61_part_0182
    gPool2p61_pool61_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0187 : BasePool := (.node gPool2p61_pool61_part_0179
    gPool2p61_pool61_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0188 : BasePool := (.node gPool2p61_pool61_part_0172
    gPool2p61_pool61_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0189 : BasePool := (.node gPool2p61_pool61_part_0157
    gPool2p61_pool61_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0190 : BasePool := (.leaf ⟨((1831, 4708, 2980), (5500,
    -1025, -1760), (-892, 3344,
    -4735)), 1, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0191 : BasePool := (.leaf ⟨((-1193, -1160, -5624), (5000,
    2615, -1600), (2824, -5120,
    457)), 1, 2, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0192 : BasePool := (.node gPool2p61_pool61_part_0190
    gPool2p61_pool61_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0193 : BasePool := (.leaf ⟨((289, -1880, 5548), (-5848,
    -415, 164), (340, -5540,
    -1895)), 1, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0194 : BasePool := (.leaf ⟨((4351, -3140, -2368), (-3932,
    -3545, -2524), (-80, 3460,
    -4735)), 2, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0195 : BasePool := (.node gPool2p61_pool61_part_0193
    gPool2p61_pool61_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0196 : BasePool := (.node gPool2p61_pool61_part_0192
    gPool2p61_pool61_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0197 : BasePool := (.leaf ⟨((1943, -4000, -3824), (-3040,
    2615, -4280),
    (4624, 3400, -1207)), 2, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0198 : BasePool := (.leaf ⟨((-1705, 4840, -2840), (3944,
    3145, 2992), (3992,
    -1040, -4169)), 4, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0199 : BasePool := (.node gPool2p61_pool61_part_0197
    gPool2p61_pool61_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0200 : BasePool := (.leaf ⟨((-4001, 3700, 2168), (-268,
    -3175, 4924),
    (4280, 3260, 2335)), 2, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0201 : BasePool := (.leaf ⟨((-5351, 1220, -2068), (-1468,
    2335, 5176), (1900,
    5240, -1825)), 4, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0202 : BasePool := (.node gPool2p61_pool61_part_0200
    gPool2p61_pool61_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0203 : BasePool := (.node gPool2p61_pool61_part_0199
    gPool2p61_pool61_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0204 : BasePool := (.node gPool2p61_pool61_part_0196
    gPool2p61_pool61_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0205 : BasePool := (.leaf ⟨((4903, -380, 3196), (2140,
    4735,
    -2720), (-2404, 3440, 4097)), 1, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0206 : BasePool := (.leaf ⟨((665, -2140, -5420), (-4060,
    3743, -1976),
    (4180, 3976, -1057)), 2, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0207 : BasePool := (.node gPool2p61_pool61_part_0205
    gPool2p61_pool61_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0208 : BasePool := (.leaf ⟨((5761, -700, 848), (-1052,
    -4825, 3164),
    (320, -3260, -4865)), 4, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0209 : BasePool := (.leaf ⟨((-5473, -1820, -1064), (1820,
    -2585, -4940),
    (1064, -4940, 2977)), 4, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0210 : BasePool := (.node gPool2p61_pool61_part_0208
    gPool2p61_pool61_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0211 : BasePool := (.node gPool2p61_pool61_part_0207
    gPool2p61_pool61_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0212 : BasePool := (.leaf ⟨((5087, -2516, 1480), (-2516,
    -5287, -340), (1480, -340, -5665)), 4, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0213 : BasePool := (.leaf ⟨((3415, 4648, 1064), (-280,
    -1111,
    5752), (4760, -3400, -425)), 2, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0214 : BasePool := (.node gPool2p61_pool61_part_0212
    gPool2p61_pool61_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0215 : BasePool := (.leaf ⟨((425, -5576, 1768), (-3400,
    1207,
    4624), (-4760, -1360, -3145)), 4, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0216 : BasePool := (.leaf ⟨((1485, -3234, -4662), (-3570,
    3213,
    -3366), (4410, 3690, -1155)), 0, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0217 : BasePool := (.node gPool2p61_pool61_part_0215
    gPool2p61_pool61_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0218 : BasePool := (.node gPool2p61_pool61_part_0214
    gPool2p61_pool61_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0219 : BasePool := (.node gPool2p61_pool61_part_0211
    gPool2p61_pool61_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0220 : BasePool := (.node gPool2p61_pool61_part_0204
    gPool2p61_pool61_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0221 : BasePool := (.leaf ⟨((5665,
    1480, 340), (-1480, 5087, 2516), (340, -2516, 5287)), 1, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0222 : BasePool := (.leaf ⟨((3745, 2728,
    3596), (1240, 3871, -4228), (-4340, 3460, 1895)), 2, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0223 : BasePool := (.node gPool2p61_pool61_part_0221
    gPool2p61_pool61_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0224 : BasePool := (.leaf ⟨((577, -5164,
    2720), (-5836, -473, 340), (-80, -2740, -5185)), 4, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0225 : BasePool := (.leaf ⟨((-457, 4576, 3640),
    (4576, -1993, 3080), (3640, 3080, -3415)), 4, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0226 : BasePool := (.node gPool2p61_pool61_part_0224
    gPool2p61_pool61_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0227 : BasePool := (.node gPool2p61_pool61_part_0223
    gPool2p61_pool61_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0228 : BasePool := (.leaf ⟨((-2665,
    -2432, 4624), (5120, -2249, 1768), (1040, 4840, 3145)), 4, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0229 : BasePool := (.leaf ⟨((985, -5764,
    452), (-4540, -1055, -3560), (3580, 248, -4639)), 4, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0230 : BasePool := (.node gPool2p61_pool61_part_0228
    gPool2p61_pool61_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0231 : BasePool := (.leaf ⟨((3935, -2380,
    -3640), (2380, 5287, -884), (3640, -884, 4513)), 1, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0232 : BasePool := (.leaf ⟨((-479, -5780, 872),
    (-4372, 935, 3796), (-3880, -340, -4385)), 2, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0233 : BasePool := (.node gPool2p61_pool61_part_0231
    gPool2p61_pool61_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0234 : BasePool := (.node gPool2p61_pool61_part_0230
    gPool2p61_pool61_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0235 : BasePool := (.node gPool2p61_pool61_part_0227
    gPool2p61_pool61_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0236 : BasePool := (.leaf ⟨((2355, 3762, 3834), (-4590,
    -765, 3570), (2790, -4434, 2637)), 0, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0237 : BasePool := (.leaf ⟨((4223,
    -1360, 3836), (2560, 5185, -980), (-3164, 2380, 4327)), 1, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0238 : BasePool := (.node gPool2p61_pool61_part_0236
    gPool2p61_pool61_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0239 : BasePool := (.leaf ⟨((5023,
    2980, 536), (-740, 2215, -5380), (-2936, 4540, 2273)), 2, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0240 : BasePool := (.leaf ⟨((-1631, 908,
    -5560), (-5620, -665, 1540), (-392, 5756, 1055)), 4, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0241 : BasePool := (.node gPool2p61_pool61_part_0239
    gPool2p61_pool61_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0242 : BasePool := (.node gPool2p61_pool61_part_0238
    gPool2p61_pool61_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0243 : BasePool := (.leaf ⟨((-4735, 2720, -2140), (3440,
    4097, -2404), (380, -3196, -4903)), 1, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0244 : BasePool := (.leaf ⟨((1055, -5560, -1540), (-392,
    -1631, 5620), (-5756, -908, -665)), 1, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0245 : BasePool := (.node gPool2p61_pool61_part_0243
    gPool2p61_pool61_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0246 : BasePool := (.leaf ⟨((599, -5800, 632), (-1768,
    425,
    5576), (-5560, -760, -1705)), 1, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0247 : BasePool := (.leaf ⟨((577, -2720, 5164), (80,
    -5185,
    -2740), (5836, 340, -473)), 1, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0248 : BasePool := (.node gPool2p61_pool61_part_0246
    gPool2p61_pool61_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0249 : BasePool := (.node gPool2p61_pool61_part_0245
    gPool2p61_pool61_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0250 : BasePool := (.node gPool2p61_pool61_part_0242
    gPool2p61_pool61_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0251 : BasePool := (.node gPool2p61_pool61_part_0235
    gPool2p61_pool61_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0252 : BasePool := (.node gPool2p61_pool61_part_0220
    gPool2p61_pool61_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0253 : BasePool := (.node gPool2p61_pool61_part_0189
    gPool2p61_pool61_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0254 : BasePool := (.node gPool2p61_pool61_part_0126
    gPool2p61_pool61_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0255 : BasePool := (.leaf ⟨((-425, 1768, -5576), (2600,
    -4951, -1768),
    (-5240, -2600, -425)), 1, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0256 : BasePool := (.leaf ⟨((535, 2320, -5360), (-5360,
    -1943, -1376),
    (-2320, 5024, 1943)), 1, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0257 : BasePool := (.node gPool2p61_pool61_part_0255
    gPool2p61_pool61_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0258 : BasePool := (.leaf ⟨((3097, 3196, -3820), (-4604,
    3553, -760),
    (1900, 3400, 4385)), 2, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0259 : BasePool := (.leaf ⟨((-5695, -1360, 340), (-1088,
    3391, -4660), (884,
    -4588, -3545)), 2, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0260 : BasePool := (.node gPool2p61_pool61_part_0258
    gPool2p61_pool61_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0261 : BasePool := (.node gPool2p61_pool61_part_0257
    gPool2p61_pool61_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0262 : BasePool := (.leaf ⟨((-5287, -1900, 1684), (340,
    -4385,
    -3880), (2516, -3400, 4063)), 2, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0263 : BasePool := (.leaf ⟨((2335, -5240, 1220), (5176,
    1825,
    -2068), (1468, 1900, 5351)), 2, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0264 : BasePool := (.node gPool2p61_pool61_part_0262
    gPool2p61_pool61_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0265 : BasePool := (.leaf ⟨((3145, -3560, 3440), (3944,
    4265,
    808), (-2992, 1880, 4681)), 2, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0266 : BasePool := (.leaf ⟨((-2615, 1720, -4960), (-4792,
    1481, 3040),
    (2144, 5408, 745)), 2, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0267 : BasePool := (.node gPool2p61_pool61_part_0265
    gPool2p61_pool61_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0268 : BasePool := (.node gPool2p61_pool61_part_0264
    gPool2p61_pool61_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0269 : BasePool := (.node gPool2p61_pool61_part_0261
    gPool2p61_pool61_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0270 : BasePool := (.leaf ⟨((-385, 1700, -5600),
    (-380, 5593, 1724), (5840, 476, -257)), 2, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0271 : BasePool := (.leaf ⟨((-535, 5072, 2896), (-5680,
    -1129, 928), (1360, -2720, 5015)), 2, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0272 : BasePool := (.node gPool2p61_pool61_part_0270
    gPool2p61_pool61_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0273 : BasePool := (.leaf ⟨((935, -5644, -1292), (5260,
    1375, -2200), (2420, -808, 5281)), 2, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0274 : BasePool := (.leaf ⟨((3145, 784, -4888), (-1360,
    5705,
    40), (4760, 1112, 3241)), 2, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0275 : BasePool := (.node gPool2p61_pool61_part_0273
    gPool2p61_pool61_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0276 : BasePool := (.node gPool2p61_pool61_part_0272
    gPool2p61_pool61_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0277 : BasePool := (.leaf ⟨((-4505, 3532, -1276), (340,
    -1601, -5632), (-3740, -4400, 1025)), 2, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0278 : BasePool := (.leaf ⟨((2201, 3868, -3820), (-4700,
    3425, 760), (2732, 2776, 4385)), 3, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0279 : BasePool := (.node gPool2p61_pool61_part_0277
    gPool2p61_pool61_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0280 : BasePool := (.leaf ⟨((-3545, -4660, 340), (436,
    95,
    5848), (-4652, 3560, 289)), 3, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0281 : BasePool := (.leaf ⟨((-2791, -1220, 5012), (-2212,
    -4865, -2416),
    (4660, -3040, 1855)), 3, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0282 : BasePool := (.node gPool2p61_pool61_part_0280
    gPool2p61_pool61_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0283 : BasePool := (.node gPool2p61_pool61_part_0279
    gPool2p61_pool61_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0284 : BasePool := (.node gPool2p61_pool61_part_0276
    gPool2p61_pool61_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0285 : BasePool := (.node gPool2p61_pool61_part_0269
    gPool2p61_pool61_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0286 : BasePool := (.leaf ⟨((-1601, 4400,
    3532), (5632, 1025, 1276), (340, 3740, -4505)), 3, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0287 : BasePool := (.leaf ⟨((-1207, 5680, 824),
    (1360, -535, 5680), (5576, 1360, -1207)), 3, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0288 : BasePool := (.node gPool2p61_pool61_part_0286
    gPool2p61_pool61_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0289 : BasePool := (.leaf ⟨((-833, -5356, -2240),
    (5644, -217, -1580), (1360, -2380, 5185)), 3, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0290 : BasePool := (.leaf ⟨((-2713, -3860, 3484),
    (2900, -4385, -2600), (4316, 520, 3937)), 4, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0291 : BasePool := (.node gPool2p61_pool61_part_0289
    gPool2p61_pool61_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0292 : BasePool := (.node gPool2p61_pool61_part_0288
    gPool2p61_pool61_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0293 : BasePool := (.leaf ⟨((1097, 4720,
    3304), (-4720, 2665, -2240), (-3304, -2240, 4297)), 4, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0294 : BasePool := (.leaf ⟨((-577, 5836, -80),
    (5164, 473, -2740), (-2720, -340, -5185)), 4, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0295 : BasePool := (.node gPool2p61_pool61_part_0293
    gPool2p61_pool61_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0296 : BasePool := (.leaf ⟨((-5633, -1456, 740),
    (-544, -833, -5780), (1540, -5620, 665)), 4, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0297 : BasePool := (.leaf ⟨((4967, 1460, 2756), (2860,
    -65, -5120), (-1244, 5680, -767)), 1, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0298 : BasePool := (.node gPool2p61_pool61_part_0296
    gPool2p61_pool61_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0299 : BasePool := (.node gPool2p61_pool61_part_0295
    gPool2p61_pool61_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0300 : BasePool := (.node gPool2p61_pool61_part_0292
    gPool2p61_pool61_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0301 : BasePool := (.leaf ⟨((-407, 5824,
    560), (-5824, -457, 520), (560, -520, 5815)), 2, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0302 : BasePool := (.leaf ⟨((4223, 1360, -3836),
    (-2560, 5185, -980), (3164, 2380, 4327)), 4, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0303 : BasePool := (.node gPool2p61_pool61_part_0301
    gPool2p61_pool61_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0304 : BasePool := (.leaf ⟨((2945, -3824, -3332),
    (3040, 4415, -2380), (4060, -532, 4199)), 4, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0305 : BasePool := (.leaf ⟨((-5567, -1760, -556), (80,
    1535, -5660), (1844, -5380, -1433)), 2, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0306 : BasePool := (.node gPool2p61_pool61_part_0304
    gPool2p61_pool61_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0307 : BasePool := (.node gPool2p61_pool61_part_0303
    gPool2p61_pool61_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0308 : BasePool := (.leaf ⟨((-3521, 3040,
    3572), (2128, -2945, 4604), (4180, 4060, 665)), 2, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0309 : BasePool := (.leaf ⟨((4511, -248, -3740),
    (40, 5855, -340), (3748, 236, 4505)), 4, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0310 : BasePool := (.node gPool2p61_pool61_part_0308
    gPool2p61_pool61_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0311 : BasePool := (.leaf ⟨((-793, -1876, -5500),
    (3124, 4543, -2000), (4900, -3200, 385)), 1, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0312 : BasePool := (.leaf ⟨((1537, -4384, -3580), (-16,
    -3713, 4540), (-5660, -1180, -985)), 4, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0313 : BasePool := (.node gPool2p61_pool61_part_0311
    gPool2p61_pool61_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0314 : BasePool := (.node gPool2p61_pool61_part_0310
    gPool2p61_pool61_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0315 : BasePool := (.node gPool2p61_pool61_part_0307
    gPool2p61_pool61_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0316 : BasePool := (.node gPool2p61_pool61_part_0300
    gPool2p61_pool61_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0317 : BasePool := (.node gPool2p61_pool61_part_0285
    gPool2p61_pool61_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0318 : BasePool := (.leaf ⟨((-5473, 1820, 1064), (-1820,
    -2585, -4940), (-1064, -4940, 2977)), 1, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0319 : BasePool := (.leaf ⟨((65, 2240, -5420), (-784,
    5375,
    2212), (5812, 700, 359)), 2, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0320 : BasePool := (.node gPool2p61_pool61_part_0318
    gPool2p61_pool61_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0321 : BasePool := (.leaf ⟨((-4199, -2380, 3332), (-532,
    -4415, -3824), (4060, -3040, 2945)), 4, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0322 : BasePool := (.leaf ⟨((5065, 1480, 2560), (-2872,
    3671, 3560), (-704, -4328, 3895)), 1, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0323 : BasePool := (.node gPool2p61_pool61_part_0321
    gPool2p61_pool61_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0324 : BasePool := (.node gPool2p61_pool61_part_0320
    gPool2p61_pool61_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0325 : BasePool := (.leaf ⟨((4777, 1480, 3064), (3400,
    -1865, -4400), (-136, 5360, -2377)), 1, 3,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0326 : BasePool := (.leaf ⟨((1727, 4064, -3860), (1936,
    -4223, -3580), (-5260, -220, -2585)), 2, 4, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0327 : BasePool := (.node gPool2p61_pool61_part_0325
    gPool2p61_pool61_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0328 : BasePool := (.leaf ⟨((311, 5848, -320), (-2600,
    425,
    5240), (5248, -136, 2615)), 4, 1, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0329 : BasePool := (.leaf ⟨((-5761, 1052, 320), (700,
    4825,
    -3260), (-848, -3164, -4865)), 1, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0330 : BasePool := (.node gPool2p61_pool61_part_0328
    gPool2p61_pool61_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0331 : BasePool := (.node gPool2p61_pool61_part_0327
    gPool2p61_pool61_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0332 : BasePool := (.node gPool2p61_pool61_part_0324
    gPool2p61_pool61_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0333 : BasePool := (.leaf ⟨((-4183, 3944, 1160), (3944,
    3383, 2720), (1160, 2720, -5065)),
    1, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0334 : BasePool := (.leaf ⟨((3967, -1220, 4144), (740,
    5735,
    980), (-4256, -140, 4033)), 1, 3, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0335 : BasePool := (.node gPool2p61_pool61_part_0333
    gPool2p61_pool61_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0336 : BasePool := (.leaf ⟨((1129, 5680, 928), (-5072,
    535,
    2896), (2720, -1360, 5015)), 1, 3, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0337 : BasePool := (.leaf ⟨((2975, -2788, -4216), (4900,
    2791, 1612), (1240, -4340, 3745)), 1, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0338 : BasePool := (.node gPool2p61_pool61_part_0336
    gPool2p61_pool61_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0339 : BasePool := (.node gPool2p61_pool61_part_0335
    gPool2p61_pool61_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0340 : BasePool := (.leaf ⟨((4447, -2600, 2804), (3560,
    4385, -1580), (-1396, 2900, 4903)), 2, 3,
    6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0341 : BasePool := (.leaf ⟨((479, 5528, 1900), (5000,
    -1375,
    2740), (3028, 1396, -4825)), 2, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0342 : BasePool := (.node gPool2p61_pool61_part_0340
    gPool2p61_pool61_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0343 : BasePool := (.leaf ⟨((1225, 5224, -2368), (4760,
    425,
    3400), (3200, -2632, -4151)), 2, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0344 : BasePool := (.leaf ⟨((1825, 5332, -1624), (2900,
    551,
    5068), (4760, -2380, -2465)), 2, 5, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0345 : BasePool := (.node gPool2p61_pool61_part_0343
    gPool2p61_pool61_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0346 : BasePool := (.node gPool2p61_pool61_part_0342
    gPool2p61_pool61_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0347 : BasePool := (.node gPool2p61_pool61_part_0339
    gPool2p61_pool61_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0348 : BasePool := (.node gPool2p61_pool61_part_0332
    gPool2p61_pool61_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0349 : BasePool := (.leaf ⟨((3145, 4912, -616), (-1360,
    1559, 5488), (4760, -2800,
    1975)), 2, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0350 : BasePool := (.leaf ⟨((3145, -2072, 4496), (-4760,
    -2729, 2072), (1360, -4760,
    -3145)), 2, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0351 : BasePool := (.node gPool2p61_pool61_part_0349
    gPool2p61_pool61_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0352 : BasePool := (.leaf ⟨((-1943, -4624, 3040), (-3824,
    -1207, -4280), (4000,
    -3400, -2615)), 3, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0353 : BasePool := (.leaf ⟨((-1831, 892, -5500), (-2980,
    4735, 1760), (4708, 3344,
    -1025)), 3, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0354 : BasePool := (.node gPool2p61_pool61_part_0352
    gPool2p61_pool61_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0355 : BasePool := (.node gPool2p61_pool61_part_0351
    gPool2p61_pool61_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0356 : BasePool := (.leaf ⟨((4609, -2320, 2788), (1088,
    5185, 2516),
    (-3460, -1460, 4505)), 3, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0357 : BasePool := (.leaf ⟨((2839, 2720, -4352), (-4448,
    3785, -536), (2560,
    3560, 3895)), 3, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0358 : BasePool := (.node gPool2p61_pool61_part_0356
    gPool2p61_pool61_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0359 : BasePool := (.leaf ⟨((2719, -2200, 4708), (-5192,
    -1375, 2356), (220,
    -5260, -2585)), 3, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0360 : BasePool := (.leaf ⟨((4777, -136, 3400), (-3064,
    2377, 4400), (-1480, -5360,
    1865)), 3, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0361 : BasePool := (.node gPool2p61_pool61_part_0359
    gPool2p61_pool61_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0362 : BasePool := (.node gPool2p61_pool61_part_0358
    gPool2p61_pool61_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0363 : BasePool := (.node gPool2p61_pool61_part_0355
    gPool2p61_pool61_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0364 : BasePool := (.leaf ⟨((95, -5864, -52), (-3160,
    -95,
    4940),
    (-4940, -52, -3161)), 3, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0365 : BasePool := (.leaf ⟨((-665, -5620, 1540), (-5780,
    833, 544), (-740,
    -1456, -5633)), 3, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0366 : BasePool := (.node gPool2p61_pool61_part_0364
    gPool2p61_pool61_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0367 : BasePool := (.leaf ⟨((95, -5492, -2056), (-4660,
    -1319, 3308),
    (-3560, 1580, -4385)), 3, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0368 : BasePool := (.leaf ⟨((863, -4916, -3080), (3316,
    -2137, 4340),
    (-4760, -2380, 2465)), 4, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0369 : BasePool := (.node gPool2p61_pool61_part_0367
    gPool2p61_pool61_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0370 : BasePool := (.node gPool2p61_pool61_part_0366
    gPool2p61_pool61_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0371 : BasePool := (.leaf ⟨((2377, -3064, 4400), (-136,
    4777, 3400), (-5360, -1480, 1865)), 4, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0372 : BasePool := (.leaf ⟨((-5857, 124, 280), (-124,
    3943,
    -4340), (-280, -4340, -3935)), 4, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0373 : BasePool := (.node gPool2p61_pool61_part_0371
    gPool2p61_pool61_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0374 : BasePool := (.leaf ⟨((2879, 4960, 1228), (-5072,
    2945, -4), (-620, -1060, 5735)), 4, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0375 : BasePool := (.leaf ⟨((865, 5540, -1720), (5596,
    -1255,
    -1228), (-1528, -1460, -5471)), 4, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0376 : BasePool := (.node gPool2p61_pool61_part_0374
    gPool2p61_pool61_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0377 : BasePool := (.node gPool2p61_pool61_part_0373
    gPool2p61_pool61_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0378 : BasePool := (.node gPool2p61_pool61_part_0370
    gPool2p61_pool61_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0379 : BasePool := (.node gPool2p61_pool61_part_0363
    gPool2p61_pool61_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0380 : BasePool := (.node gPool2p61_pool61_part_0348
    gPool2p61_pool61_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0381 : BasePool := (.node gPool2p61_pool61_part_0317
    gPool2p61_pool61_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0382 : BasePool := (.leaf ⟨((-1409, -5680, -388), (-1312,
    -65, 5716), (-5540, 1460, -1255)), 4, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0383 : BasePool := (.leaf ⟨((-1207, 5680, -824), (1360,
    -535, -5680), (-5576, -1360, -1207)), 4, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0384 : BasePool := (.node gPool2p61_pool61_part_0382
    gPool2p61_pool61_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0385 : BasePool := (.leaf ⟨((935, -5780, 340), (-5588,
    -991,
    -1480), (1516, -88, -5665)), 4, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0386 : BasePool := (.leaf ⟨((-535, 5680, 1360), (1360,
    -1207, 5576), (5680, 824, -1207)), 4, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0387 : BasePool := (.node gPool2p61_pool61_part_0385
    gPool2p61_pool61_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0388 : BasePool := (.node gPool2p61_pool61_part_0384
    gPool2p61_pool61_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0389 : BasePool := (.leaf ⟨((935, 1516, -5588), (-340,
    5665,
    1480), (5780, 88, 991)), 4, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0390 : BasePool := (.leaf ⟨((-1129, 2720, 5072), (928,
    -5015, 2896), (5680, 1360, 535)), 1, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0391 : BasePool := (.node gPool2p61_pool61_part_0389
    gPool2p61_pool61_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0392 : BasePool := (.leaf ⟨((-1825, 5240, -1900), (536,
    -1825, -5548), (-5548, -1900, 89)), 1, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0393 : BasePool := (.leaf ⟨((5695, 340, 1360), (268,
    -5849,
    340), (1376, -268, -5695)), 1, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0394 : BasePool := (.node gPool2p61_pool61_part_0392
    gPool2p61_pool61_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0395 : BasePool := (.node gPool2p61_pool61_part_0391
    gPool2p61_pool61_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0396 : BasePool := (.node gPool2p61_pool61_part_0388
    gPool2p61_pool61_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0397 : BasePool := (.leaf ⟨((3425, 4760, 100), (-3304,
    2465,
    -4172), (-3428, 2380, 4121)), 2, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0398 : BasePool := (.leaf ⟨((-1753, -796, -5540), (-5596,
    353, 1720), (100, 5800, -865)), 2, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0399 : BasePool := (.node gPool2p61_pool61_part_0397
    gPool2p61_pool61_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0400 : BasePool := (.leaf ⟨((95, 5492, 2056), (4660,
    -1319,
    3308), (3560, 1580, -4385)), 2, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0401 : BasePool := (.leaf ⟨((2903, -5096, 40), (-3304,
    -1847, 4480), (-3880, -2240, -3785)), 4, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0402 : BasePool := (.node gPool2p61_pool61_part_0400
    gPool2p61_pool61_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0403 : BasePool := (.node gPool2p61_pool61_part_0399
    gPool2p61_pool61_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0404 : BasePool := (.leaf ⟨((2791, 4340, -2788), (-1612,
    3745, 4216), (4900, -1240, 2975)), 4, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0405 : BasePool := (.leaf ⟨((-737, 5380, 2216), (-4420,
    935,
    -3740), (-3784, -2140, 3937)), 2, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0406 : BasePool := (.node gPool2p61_pool61_part_0404
    gPool2p61_pool61_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0407 : BasePool := (.leaf ⟨((2335, -3260, 4280), (3460,
    -2663, -3916), (4120, 4084, 863)), 2, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0408 : BasePool := (.leaf ⟨((-5593, 476, 1700), (1724,
    257,
    5600), (380, 5840, -385)), 1, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0409 : BasePool := (.node gPool2p61_pool61_part_0407
    gPool2p61_pool61_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0410 : BasePool := (.node gPool2p61_pool61_part_0406
    gPool2p61_pool61_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0411 : BasePool := (.node gPool2p61_pool61_part_0403
    gPool2p61_pool61_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0412 : BasePool := (.node gPool2p61_pool61_part_0396
    gPool2p61_pool61_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0413 : BasePool := (.leaf ⟨((1055, -5572, 1496), (-3260,
    679, 4828), (-4760, -1700, -2975)),
    1, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0414 : BasePool := (.leaf ⟨((-4385, 3820, -760), (-2732,
    -2201, 4700), (2776, 3868, 3425)), 2, 1,
    6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0415 : BasePool := (.node gPool2p61_pool61_part_0413
    gPool2p61_pool61_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0416 : BasePool := (.leaf ⟨((2215, -4748, 2636), (-5420,
    -2111, 752), (340, -2720, -5185)), 2, 5,
    14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0417 : BasePool := (.leaf ⟨((2377, 5000, 1936), (5240,
    -2615, 320), (1136, 1600, -5527)), 3, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0418 : BasePool := (.node gPool2p61_pool61_part_0416
    gPool2p61_pool61_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0419 : BasePool := (.node gPool2p61_pool61_part_0415
    gPool2p61_pool61_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0420 : BasePool := (.leaf ⟨((1225, 4352, 3736), (-3200,
    3689, -3248), (-4760, -1360, 3145)), 3, 5,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0421 : BasePool := (.leaf ⟨((-2465, -5320, 140), (-952,
    289,
    -5780), (5236, -2452, -985)), 4, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0422 : BasePool := (.node gPool2p61_pool61_part_0420
    gPool2p61_pool61_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0423 : BasePool := (.leaf ⟨((4777, -1480, -3064), (-3400,
    -1865, -4400), (136, 5360, -2377)), 4, 2, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0424 : BasePool := (.leaf ⟨((1225, -2368, -5224), (-3200,
    4151, -2632), (4760, 3400, -425)), 4, 5, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0425 : BasePool := (.node gPool2p61_pool61_part_0423
    gPool2p61_pool61_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0426 : BasePool := (.node gPool2p61_pool61_part_0422
    gPool2p61_pool61_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0427 : BasePool := (.node gPool2p61_pool61_part_0419
    gPool2p61_pool61_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0428 : BasePool := (.leaf ⟨((2615, 1720, 4960), (3400,
    -4777, -136), (4000, 2936,
    -3127)), 4, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0429 : BasePool := (.leaf ⟨((-425, -5752, 1064), (3400,
    -1111, -4648), (4760, 280,
    3415)), 4, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0430 : BasePool := (.node gPool2p61_pool61_part_0428
    gPool2p61_pool61_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0431 : BasePool := (.leaf ⟨((919, -80, 5792), (-2992,
    5015,
    544), (-4960, -3040,
    745)), 2, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0432 : BasePool := (.leaf ⟨((1879, -2728, 4840), (4840,
    -1705, -2840), (2728, 4904, 1705)),
    3, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0433 : BasePool := (.node gPool2p61_pool61_part_0431
    gPool2p61_pool61_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0434 : BasePool := (.node gPool2p61_pool61_part_0430
    gPool2p61_pool61_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0435 : BasePool := (.leaf ⟨((-2061, 5490, -102), (-5310,
    -1965, 1530), (1398, 630,
    5661)), 0, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0436 : BasePool := (.leaf ⟨((-3553, -4504, -1220), (1496,
    353, -5660), (4420, -3740, 935)),
    2, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0437 : BasePool := (.node gPool2p61_pool61_part_0435
    gPool2p61_pool61_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0438 : BasePool := (.leaf ⟨((-2329, 2228, 4900), (-2380,
    -5215, 1240), (4828, -1496,
    2975)), 2, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0439 : BasePool := (.leaf ⟨((1879, 4840, -2728), (2728,
    1705, 4904), (4840, -2840,
    -1705)), 2, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0440 : BasePool := (.node gPool2p61_pool61_part_0438
    gPool2p61_pool61_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0441 : BasePool := (.node gPool2p61_pool61_part_0437
    gPool2p61_pool61_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0442 : BasePool := (.node gPool2p61_pool61_part_0434
    gPool2p61_pool61_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0443 : BasePool := (.node gPool2p61_pool61_part_0427
    gPool2p61_pool61_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0444 : BasePool := (.node gPool2p61_pool61_part_0412
    gPool2p61_pool61_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0445 : BasePool := (.leaf ⟨((3895, -3560, -2560),
    (-536, -3785, 4448), (-4352, -2720, -2839)), 2, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0446 : BasePool := (.leaf ⟨((311, -5848, -320), (2600,
    425, -5240), (5248, 136, 2615)), 2, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0447 : BasePool := (.node gPool2p61_pool61_part_0445
    gPool2p61_pool61_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0448 : BasePool := (.leaf ⟨((-3455, 4672, -796), (-1360,
    -1921, -5372), (-4540, -2980, 2215)), 2, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0449 : BasePool := (.leaf ⟨((5185, -2320, -1460), (-1088,
    -4609, 3460), (-2516, -2788, -4505)), 3, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0450 : BasePool := (.node gPool2p61_pool61_part_0448
    gPool2p61_pool61_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0451 : BasePool := (.node gPool2p61_pool61_part_0447
    gPool2p61_pool61_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0452 : BasePool := (.leaf ⟨((-1313, -5716,
    40), (2284, -487, 5380), (-5240, 1220, 2335)), 3, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0453 : BasePool := (.leaf ⟨((-2905, -4964, 1148),
    (-3740, 2975, 3400), (-3460, 952, -4639)), 3, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0454 : BasePool := (.node gPool2p61_pool61_part_0452
    gPool2p61_pool61_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0455 : BasePool := (.leaf ⟨((1825, -5332, 1624),
    (-2900, 551, 5068), (-4760, -2380, -2465)), 3, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0456 : BasePool := (.leaf ⟨((1207, 5576, -1360),
    (-824, -1207, -5680), (-5680, 1360, 535)), 4, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0457 : BasePool := (.node gPool2p61_pool61_part_0455
    gPool2p61_pool61_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0458 : BasePool := (.node gPool2p61_pool61_part_0454
    gPool2p61_pool61_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0459 : BasePool := (.node gPool2p61_pool61_part_0451
    gPool2p61_pool61_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0460 : BasePool := (.leaf ⟨((1727, -4064, -3860), (-1936,
    -4223, 3580), (-5260, 220, -2585)), 4, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0461 : BasePool := (.leaf ⟨((193, 5024, 3020), (-976,
    3007,
    -4940), (-5780, -340, 935)), 4, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0462 : BasePool := (.node gPool2p61_pool61_part_0460
    gPool2p61_pool61_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0463 : BasePool := (.leaf ⟨((1879, -2728, -4840), (4840,
    -1705, 2840), (-2728, -4904, 1705)), 4, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0464 : BasePool := (.leaf ⟨((961, 3440, 4652), (-4448,
    3455,
    -1636), (-3700, -3260, 3175)), 4, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0465 : BasePool := (.node gPool2p61_pool61_part_0463
    gPool2p61_pool61_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0466 : BasePool := (.node gPool2p61_pool61_part_0462
    gPool2p61_pool61_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0467 : BasePool := (.leaf ⟨((-737, -5380, 2216), (4420,
    935,
    3740), (-3784, 2140, 3937)), 4, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0468 : BasePool := (.leaf ⟨((-833, 4340, -3856), (-5780,
    -985, 140), (-544, 3820, 4417)), 4, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0469 : BasePool := (.node gPool2p61_pool61_part_0467
    gPool2p61_pool61_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0470 : BasePool := (.leaf ⟨((1591, -1888, -5320), (5600,
    1225, 1240), (712, -5416, 2135)), 4, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0471 : BasePool := (.leaf ⟨((-407,
    -5824, 560), (5824, -457, -520), (560, 520, 5815)), 4, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0472 : BasePool := (.node gPool2p61_pool61_part_0470
    gPool2p61_pool61_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0473 : BasePool := (.node gPool2p61_pool61_part_0469
    gPool2p61_pool61_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0474 : BasePool := (.node gPool2p61_pool61_part_0466
    gPool2p61_pool61_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0475 : BasePool := (.node gPool2p61_pool61_part_0459
    gPool2p61_pool61_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0476 : BasePool := (.leaf ⟨((935, 5644, -1292), (-5260,
    1375, 2200), (2420, 808, 5281)), 4, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0477 : BasePool := (.leaf ⟨((-353, 796, -5800), (-5596,
    -1753, 100), (-1720, 5540, 865)), 2, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0478 : BasePool := (.node gPool2p61_pool61_part_0476
    gPool2p61_pool61_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0479 : BasePool := (.leaf ⟨((-4199, -3332, -2380), (4060,
    -2945, -3040), (532, -3824, 4415)), 2, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0480 : BasePool := (.leaf ⟨((1943, 4000, 3824), (3040,
    2615,
    -4280), (-4624, 3400, -1207)), 3, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0481 : BasePool := (.node gPool2p61_pool61_part_0479
    gPool2p61_pool61_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0482 : BasePool := (.node gPool2p61_pool61_part_0478
    gPool2p61_pool61_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0483 : BasePool := (.leaf ⟨((-799, -5768, -700), (-4760,
    1055, -3260), (3332, 124, -4825)), 3, 4,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0484 : BasePool := (.leaf ⟨((-4135, 476, 4132), (-3740,
    -2975, -3400), (1820, -5032, 2401)), 2, 6, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0485 : BasePool := (.node gPool2p61_pool61_part_0483
    gPool2p61_pool61_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0486 : BasePool := (.leaf ⟨((3391, 1088, -4660), (1360,
    -5695, -340), (-4588, -884, -3545)), 4, 1, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0487 : BasePool := (.leaf ⟨((3481, -340, -4708), (1292,
    5695, 544), (4540, -1360, 3455)), 4, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0488 : BasePool := (.node gPool2p61_pool61_part_0486
    gPool2p61_pool61_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0489 : BasePool := (.node gPool2p61_pool61_part_0485
    gPool2p61_pool61_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0490 : BasePool := (.node gPool2p61_pool61_part_0482
    gPool2p61_pool61_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0491 : BasePool := (.leaf ⟨((599, 5800, -632), (1768,
    425,
    5576), (5560, -760, -1705)), 4,
    3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0492 : BasePool := (.leaf ⟨((-2791, -5012, -1220), (4660,
    -1855, -3040), (2212, -2416, 4865)), 4, 4,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0493 : BasePool := (.node gPool2p61_pool61_part_0491
    gPool2p61_pool61_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0494 : BasePool := (.leaf ⟨((1921, -5540, 128), (-5372,
    -1895, -1396), (1360, 340, -5695)), 2, 2,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0495 : BasePool := (.leaf ⟨((479, 5000, 3028), (-5528,
    1375,
    -1396), (-1900, -2740, 4825)), 2, 3, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0496 : BasePool := (.node gPool2p61_pool61_part_0494
    gPool2p61_pool61_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0497 : BasePool := (.node gPool2p61_pool61_part_0493
    gPool2p61_pool61_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0498 : BasePool := (.leaf ⟨((-65, 5044, -2992), (-2860,
    2585, 4420), (5120, 1508, 2431)), 2,
    6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0499 : BasePool := (.leaf ⟨((-3785, -3880, -2240),
    (-4312,
    2359, 3200), (-1216, 3712, -4375)), 3, 1,
    7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0500 : BasePool := (.node gPool2p61_pool61_part_0498
    gPool2p61_pool61_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0501 : BasePool := (.leaf ⟨((-5593, -1724, 380), (476,
    -257,
    5840), (-1700, 5600, 385)), 3, 1, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0502 : BasePool := (.leaf ⟨((-2615, 5120, -1160), (1600,
    -457, -5624), (-5000, -2824, -1193)), 3, 6, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0503 : BasePool := (.node gPool2p61_pool61_part_0501
    gPool2p61_pool61_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0504 : BasePool := (.node gPool2p61_pool61_part_0500
    gPool2p61_pool61_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0505 : BasePool := (.node gPool2p61_pool61_part_0497
    gPool2p61_pool61_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0506 : BasePool := (.node gPool2p61_pool61_part_0490
    gPool2p61_pool61_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0507 : BasePool := (.node gPool2p61_pool61_part_0475
    gPool2p61_pool61_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0508 : BasePool := (.node gPool2p61_pool61_part_0444
    gPool2p61_pool61_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0509 : BasePool := (.node gPool2p61_pool61_part_0381
    gPool2p61_pool61_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p61_pool61_part_0510 : BasePool := (.node gPool2p61_pool61_part_0254
    gPool2p61_pool61_part_0509)

/-- Generated certificate root. -/
noncomputable def pool61 : BasePool := gPool2p61_pool61_part_0510

theorem pool61_ok : poolValid 17 23 dirs17 dirs23 pool61 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
