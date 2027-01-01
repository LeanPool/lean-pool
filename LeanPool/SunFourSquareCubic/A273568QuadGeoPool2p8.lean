/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p8 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool8` for the quad geo pool2p8 case. -/
noncomputable abbrev gPool2p8_pool8_part_0000 : BasePool := (.leaf ⟨((4769, 1592, -3020), (-3160,
    95, -4940), (-1292, 5644, 935)), 2, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0001 : BasePool := (.leaf ⟨((4135, -3020, -2860), (-788,
    3391,
    -4720), (4084, 3712, 1985)), 2, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0002 : BasePool := (.node gPool2p8_pool8_part_0000
    gPool2p8_pool8_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0003 : BasePool := (.leaf ⟨((-2839, 4448, 2560), (-2720,
    -3785, 3560), (4352, 536, 3895)), 2, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0004 : BasePool := (.leaf ⟨((-833, 3856, 4340), (-544,
    -4417,
    3820), (5780, 140, 985)), 2, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0005 : BasePool := (.node gPool2p8_pool8_part_0003
    gPool2p8_pool8_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0006 : BasePool := (.node gPool2p8_pool8_part_0002
    gPool2p8_pool8_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0007 : BasePool := (.leaf ⟨((-5407, 1880, 1276), (1480,
    415, 5660), (1724, 5540, -857)), 2, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0008 : BasePool := (.leaf ⟨((3871, 1240, -4228), (2728,
    3745,
    3596), (3460, -4340, 1895)), 2, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0009 : BasePool := (.node gPool2p8_pool8_part_0007
    gPool2p8_pool8_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0010 : BasePool := (.leaf ⟨((-2975, 1240, -4900), (-1496,
    5215, 2228), (4828, 2380, -2329)), 2, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0011 : BasePool := (.leaf ⟨((1727, -1936, 5260), (4064,
    4223,
    220), (-3860, 3580, 2585)), 2, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0012 : BasePool := (.node gPool2p8_pool8_part_0010
    gPool2p8_pool8_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0013 : BasePool := (.node gPool2p8_pool8_part_0009
    gPool2p8_pool8_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0014 : BasePool := (.node gPool2p8_pool8_part_0006
    gPool2p8_pool8_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0015 : BasePool := (.leaf ⟨((415, -5540,
    1880), (-5660, -857, -1276), (1480, -1724, -5407)), 2, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0016 : BasePool := (.leaf ⟨((425, -5848, 136),
    (-5800, -439, -752), (760, -80, -5815)), 2, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0017 : BasePool := (.node gPool2p8_pool8_part_0015
    gPool2p8_pool8_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0018 : BasePool := (.leaf ⟨((-2905, 5012, 916),
    (-2060, -191, -5488), (-4660, -3040, 1855)), 2, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0019 : BasePool := (.leaf ⟨((-425, 2632, -5224),
    (-3400, 4151, 2368), (4760, 3200, 1225)), 2, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0020 : BasePool := (.node gPool2p8_pool8_part_0018
    gPool2p8_pool8_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0021 : BasePool := (.node gPool2p8_pool8_part_0017
    gPool2p8_pool8_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0022 : BasePool := (.leaf ⟨((-4865, 2800,
    1700), (-3040, -4993, -476), (1220, -1276, 5593)), 2, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0023 : BasePool := (.leaf ⟨((-4735, 2012,
    -2816), (380, -4441, -3812), (-3440, -3260, 3455)), 2, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0024 : BasePool := (.node gPool2p8_pool8_part_0022
    gPool2p8_pool8_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0025 : BasePool := (.leaf ⟨((5695, 268,
    1376), (340, -5849, -268), (1360, 340, -5695)), 2, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0026 : BasePool := (.leaf ⟨((935, -4372, 3796),
    (-5780, -479, 872), (-340, -3880, -4385)), 2, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0027 : BasePool := (.node gPool2p8_pool8_part_0025
    gPool2p8_pool8_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0028 : BasePool := (.node gPool2p8_pool8_part_0024
    gPool2p8_pool8_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0029 : BasePool := (.node gPool2p8_pool8_part_0021
    gPool2p8_pool8_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0030 : BasePool := (.node gPool2p8_pool8_part_0014
    gPool2p8_pool8_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0031 : BasePool := (.leaf ⟨((-3425, 4760, 100), (4216,
    2975,
    2788), (2212, 1700, -5159)), 3, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0032 : BasePool := (.leaf ⟨((-1183, 3640, -4444), (-5560,
    415,
    1820), (1444, 4580, 3367)), 3, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0033 : BasePool := (.node gPool2p8_pool8_part_0031
    gPool2p8_pool8_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0034 : BasePool := (.leaf ⟨((2975, -740, 5000), (-476,
    5735,
    1132), (-5032, -980, 2849)), 3, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0035 : BasePool := (.leaf ⟨((3383,
    2200, 4256), (4760, -2135, -2680), (544, 5000, -3017)), 3, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0036 : BasePool := (.node gPool2p8_pool8_part_0034
    gPool2p8_pool8_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0037 : BasePool := (.node gPool2p8_pool8_part_0033
    gPool2p8_pool8_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0038 : BasePool := (.leaf ⟨((-2665, 4720, 2240), (3472,
    3479,
    -3200), (-3904, -128, -4375)), 3, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0039 : BasePool := (.leaf ⟨((1375, 5192, 2356), (2200,
    -2719,
    4708), (5260, -220, -2585)), 3, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0040 : BasePool := (.node gPool2p8_pool8_part_0038
    gPool2p8_pool8_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0041 : BasePool := (.leaf ⟨((1985, -2060, 5120), (5420,
    1753,
    -1396), (-1040, 5204, 2497)), 3, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0042 : BasePool := (.leaf ⟨((5215, -2680, -140), (1160,
    2527,
    -5164), (2420, 4564, 2777)), 3, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0043 : BasePool := (.node gPool2p8_pool8_part_0041
    gPool2p8_pool8_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0044 : BasePool := (.node gPool2p8_pool8_part_0040
    gPool2p8_pool8_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0045 : BasePool := (.node gPool2p8_pool8_part_0037
    gPool2p8_pool8_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0046 : BasePool := (.leaf ⟨((-3145, 4624, -1768), (3440,
    535,
    -4720), (-3560, -3568, -2999)), 3, 5,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0047 : BasePool := (.leaf ⟨((3935, -4340, -280), (4340,
    3943,
    -124), (280, -124, 5857)), 3, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0048 : BasePool := (.node gPool2p8_pool8_part_0046
    gPool2p8_pool8_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0049 : BasePool := (.leaf ⟨((2665, -4720, -2240), (4720,
    1097,
    3304), (-2240, -3304, 4297)), 3, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0050 : BasePool := (.leaf ⟨((-4505, 1892, 3244), (-3740,
    -2719, -3608), (340, -4840, 3295)), 3, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0051 : BasePool := (.node gPool2p8_pool8_part_0049
    gPool2p8_pool8_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0052 : BasePool := (.node gPool2p8_pool8_part_0048
    gPool2p8_pool8_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0053 : BasePool := (.leaf ⟨((4897, 1496, -2860), (1496,
    3553,
    4420), (2860, -4420, 2585)), 4, 1, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0054 : BasePool := (.leaf ⟨((-1025, 4400, 3740), (-5632,
    -1601, 340), (1276, -3532, 4505)), 4, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0055 : BasePool := (.node gPool2p8_pool8_part_0053
    gPool2p8_pool8_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0056 : BasePool := (.leaf ⟨((4279, -2128, -3400), (-2800,
    1975, -4760), (2872, 5096, 425)), 4, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0057 : BasePool := (.leaf ⟨((4417, 2156, 3200), (2956,
    -5017,
    -700), (2480, 2140, -4865)), 4, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0058 : BasePool := (.node gPool2p8_pool8_part_0056
    gPool2p8_pool8_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0059 : BasePool := (.node gPool2p8_pool8_part_0055
    gPool2p8_pool8_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0060 : BasePool := (.node gPool2p8_pool8_part_0052
    gPool2p8_pool8_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0061 : BasePool := (.node gPool2p8_pool8_part_0045
    gPool2p8_pool8_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0062 : BasePool := (.node gPool2p8_pool8_part_0030
    gPool2p8_pool8_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0063 : BasePool := (.leaf ⟨((5761, 848, -700), (320, -4865,
    -3260), (-1052,
    3164, -4825)), 4, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0064 : BasePool := (.leaf ⟨((2335, -4120, -3460), (-4328,
    -3679, 1460), (-3196,
    1972, -4505)), 4, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0065 : BasePool := (.node gPool2p8_pool8_part_0063
    gPool2p8_pool8_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0066 : BasePool := (.leaf ⟨((4553, 2104, 3040), (-2504,
    5303,
    80), (-2720,
    -1360, 5015)), 4, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0067 : BasePool := (.leaf ⟨((-2849, 980, -5032), (1132,
    5735,
    476), (5000, -740,
    -2975)), 4, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0068 : BasePool := (.node gPool2p8_pool8_part_0066
    gPool2p8_pool8_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0069 : BasePool := (.node gPool2p8_pool8_part_0065
    gPool2p8_pool8_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0070 : BasePool := (.leaf ⟨((-4513, 3640, -884), (-3640,
    -3935, 2380),
    (884, 2380, 5287)), 4, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0071 : BasePool := (.leaf ⟨((5225, -1760, -2000), (2656,
    3785,
    3608), (208,
    -4120, 4169)), 4, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0072 : BasePool := (.node gPool2p8_pool8_part_0070
    gPool2p8_pool8_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0073 : BasePool := (.leaf ⟨((5287, -340, 2516), (340,
    -5665,
    -1480), (2516,
    1480, -5087)), 4, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0074 : BasePool := (.leaf ⟨((2975, -740, -5000), (-4964,
    665,
    -3052), (952, 5780,
    -289)), 4, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0075 : BasePool := (.node gPool2p8_pool8_part_0073
    gPool2p8_pool8_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0076 : BasePool := (.node gPool2p8_pool8_part_0072
    gPool2p8_pool8_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0077 : BasePool := (.node gPool2p8_pool8_part_0069
    gPool2p8_pool8_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0078 : BasePool := (.leaf ⟨((5449, 80, 2168), (-2032,
    -1865,
    5176),
    (760, -5560, -1705)), 4, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0079 : BasePool := (.leaf ⟨((-5017, 700, 2956), (-2140,
    -4865,
    -2480), (2156,
    -3200, 4417)), 4, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0080 : BasePool := (.node gPool2p8_pool8_part_0078
    gPool2p8_pool8_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0081 : BasePool := (.leaf ⟨((-5225, 1760, 2000), (-544,
    -5015,
    2992),
    (2608, 2480, 4631)), 4, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0082 : BasePool := (.leaf ⟨((4639, 1148, -3400), (-3460,
    2905,
    -3740), (952,
    4964, 2975)), 4, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0083 : BasePool := (.node gPool2p8_pool8_part_0081
    gPool2p8_pool8_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0084 : BasePool := (.node gPool2p8_pool8_part_0080
    gPool2p8_pool8_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0085 : BasePool := (.leaf ⟨((1943, -5024, 2320), (-1376,
    1943,
    5360),
    (-5360, -2320, -535)), 4, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0086 : BasePool := (.leaf ⟨((5665, 1388, -616), (980,
    -5159,
    -2612), (-1160,
    2420, -5215)), 4, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0087 : BasePool := (.node gPool2p8_pool8_part_0085
    gPool2p8_pool8_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0088 : BasePool := (.leaf ⟨((3935, 280, -4340), (-280,
    5857,
    124), (4340,
    124, 3943)), 4, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0089 : BasePool := (.leaf ⟨((1955, -3910, 3910), (5474,
    1955,
    -782), (-782, 3910,
    4301)), 2, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0090 : BasePool := (.node gPool2p8_pool8_part_0088
    gPool2p8_pool8_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0091 : BasePool := (.node gPool2p8_pool8_part_0087
    gPool2p8_pool8_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0092 : BasePool := (.node gPool2p8_pool8_part_0084
    gPool2p8_pool8_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0093 : BasePool := (.node gPool2p8_pool8_part_0077
    gPool2p8_pool8_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0094 : BasePool := (.leaf ⟨((-765, -5610, -1530), (-3570,
    -765, 4590), (-4590, 1530, -3315)), 0, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0095 : BasePool := (.leaf ⟨((115, -5290, -2530), (3910,
    1955,
    -3910), (4370, -1610, 3565)), 4, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0096 : BasePool := (.node gPool2p8_pool8_part_0094
    gPool2p8_pool8_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0097 : BasePool := (.leaf ⟨((-5635, -1610, -230), (-782,
    1955,
    5474), (-1426, 5290, -2093)), 4, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0098 : BasePool := (.leaf ⟨((-1683, 306, 5610), (-5406,
    -1683,
    -1530), (1530, -5610, 765)), 0, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0099 : BasePool := (.node gPool2p8_pool8_part_0097
    gPool2p8_pool8_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0100 : BasePool := (.node gPool2p8_pool8_part_0096
    gPool2p8_pool8_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0101 : BasePool := (.leaf ⟨((765, 5406, 2142), (-4590,
    -765, 3570), (3570, -2142, 4131)), 0, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0102 : BasePool := (.leaf ⟨((-425, 4760, -3400), (3400,
    2975,
    3740), (4760, -1700, -2975)), 4, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0103 : BasePool := (.node gPool2p8_pool8_part_0101
    gPool2p8_pool8_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0104 : BasePool := (.leaf ⟨((-765, 3570, -4590), (-2142,
    4131, 3570), (5406, 2142, 765)), 0, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0105 : BasePool := (.leaf ⟨((2839, 4352, 2720), (-4352,
    3689,
    -1360), (-2720, -1360, 5015)), 4, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0106 : BasePool := (.node gPool2p8_pool8_part_0104
    gPool2p8_pool8_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0107 : BasePool := (.node gPool2p8_pool8_part_0103
    gPool2p8_pool8_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0108 : BasePool := (.node gPool2p8_pool8_part_0100
    gPool2p8_pool8_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0109 : BasePool := (.leaf ⟨((-5015, 2720,
    -1360), (-544, -3383, -4760), (-2992, -3944, 3145)), 4, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0110 : BasePool := (.leaf ⟨((675, 5490, 1950),
    (4650, 675, -3510), (-3510, 1950, -4275)), 0, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0111 : BasePool := (.node gPool2p8_pool8_part_0109
    gPool2p8_pool8_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0112 : BasePool := (.leaf ⟨((-4163, -2530,
    -3266), (1334, 3565, -4462), (3910, -3910, -1955)), 3, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0113 : BasePool := (.leaf ⟨((4097, -3740,
    -1904), (-3196, -4505, 1972), (-2720, -340, -5185)), 4, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0114 : BasePool := (.node gPool2p8_pool8_part_0112
    gPool2p8_pool8_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0115 : BasePool := (.node gPool2p8_pool8_part_0111
    gPool2p8_pool8_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0116 : BasePool := (.leaf ⟨((65, 5360, 2380), (-5680, -535,
    1360), (1460, -2320, 5185)), 2, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0117 : BasePool := (.leaf ⟨((1965,
    -630, 5490), (3330, -4515, -1710), (4410, 3690, -1155)), 0, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0118 : BasePool := (.node gPool2p8_pool8_part_0116
    gPool2p8_pool8_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0119 : BasePool := (.leaf ⟨((1965,
    -3330, 4410), (630, -4515, -3690), (5490, 1710, -1155)), 0, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0120 : BasePool := (.leaf ⟨((-1341, 5562,
    1290), (-1062, 1059, -5670), (-5610, -1530, 765)), 0, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0121 : BasePool := (.node gPool2p8_pool8_part_0119
    gPool2p8_pool8_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0122 : BasePool := (.node gPool2p8_pool8_part_0118
    gPool2p8_pool8_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0123 : BasePool := (.node gPool2p8_pool8_part_0115
    gPool2p8_pool8_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0124 : BasePool := (.node gPool2p8_pool8_part_0108
    gPool2p8_pool8_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0125 : BasePool := (.node gPool2p8_pool8_part_0093
    gPool2p8_pool8_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0126 : BasePool := (.node gPool2p8_pool8_part_0062
    gPool2p8_pool8_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0127 : BasePool := (.leaf ⟨((2403, 4854, -2250), (4650,
    -675,
    3510), (2646, -3222, -4125)),
    0, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0128 : BasePool := (.leaf ⟨((2835, -2910, 4230), (-642,
    -4995,
    -3006), (5094, 990, -2733)), 0, 2,
    8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0129 : BasePool := (.node gPool2p8_pool8_part_0127
    gPool2p8_pool8_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0130 : BasePool := (.leaf ⟨((-1965, -4410, 3330), (3798,
    -3645, -2586), (4014, 1290, 4077)), 0, 2,
    14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0131 : BasePool := (.leaf ⟨((-1059, 5670, 1062), (-1530,
    765,
    -5610), (-5562, -1290, 1341)), 0, 3, 7,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0132 : BasePool := (.node gPool2p8_pool8_part_0130
    gPool2p8_pool8_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0133 : BasePool := (.node gPool2p8_pool8_part_0129
    gPool2p8_pool8_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0134 : BasePool := (.leaf ⟨((-1409, -5680, 388), (-1312,
    -65,
    -5716), (5540, -1460, -1255)),
    3, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0135 : BasePool := (.leaf ⟨((-2839, -4448, -2560), (2720,
    -3785, 3560), (-4352, 536, 3895)), 3, 4,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0136 : BasePool := (.node gPool2p8_pool8_part_0134
    gPool2p8_pool8_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0137 : BasePool := (.leaf ⟨((-2585, 4988, 1684), (3580,
    3041,
    -3512), (-3860, -520, -4385)), 3,
    5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0138 : BasePool := (.leaf ⟨((439, -5848, 80), (-5800, -425,
    760), (-752, -136, -5815)), 4, 1, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0139 : BasePool := (.node gPool2p8_pool8_part_0137
    gPool2p8_pool8_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0140 : BasePool := (.node gPool2p8_pool8_part_0136
    gPool2p8_pool8_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0141 : BasePool := (.node gPool2p8_pool8_part_0133
    gPool2p8_pool8_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0142 : BasePool := (.leaf ⟨((2975, 4900, 1240), (2788,
    -2791,
    4340), (4216, -1612,
    -3745)), 4, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0143 : BasePool := (.leaf ⟨((-4301, -3910, 782), (782,
    -1955,
    -5474), (3910, -3910,
    1955)), 4, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0144 : BasePool := (.node gPool2p8_pool8_part_0142
    gPool2p8_pool8_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0145 : BasePool := (.leaf ⟨((115, 1150, -5750), (-1150,
    -5635,
    -1150), (-5750, 1150,
    115)), 1, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0146 : BasePool := (.leaf ⟨((-5635, 1150, 1150), (-1150,
    115,
    -5750), (-1150, -5750, 115)),
    4, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0147 : BasePool := (.node gPool2p8_pool8_part_0145
    gPool2p8_pool8_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0148 : BasePool := (.node gPool2p8_pool8_part_0144
    gPool2p8_pool8_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0149 : BasePool := (.leaf ⟨((3213, 3570, -3366), (-4590,
    765,
    -3570), (-1734, 4590,
    3213)), 0, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0150 : BasePool := (.leaf ⟨((-765, 4590, -3570), (-5406,
    765,
    2142), (2142, 3570, 4131)),
    0, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0151 : BasePool := (.node gPool2p8_pool8_part_0149
    gPool2p8_pool8_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0152 : BasePool := (.leaf ⟨((-5267, 2530, 506), (-506, 115,
    -5842), (-2530, -5290, 115)),
    2, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0153 : BasePool := (.leaf ⟨((5405, 1610, 1610), (-322,
    -3565,
    4646), (2254, -4370, -3197)), 1, 3,
    8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0154 : BasePool := (.node gPool2p8_pool8_part_0152
    gPool2p8_pool8_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0155 : BasePool := (.node gPool2p8_pool8_part_0151
    gPool2p8_pool8_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0156 : BasePool := (.node gPool2p8_pool8_part_0148
    gPool2p8_pool8_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0157 : BasePool := (.node gPool2p8_pool8_part_0141
    gPool2p8_pool8_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0158 : BasePool := (.leaf ⟨((-2461, -1150, 5198), (5290,
    115,
    2530),
    (-598, 5750, 989)), 1, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0159 : BasePool := (.leaf ⟨((-5635, 230, 1610), (1426,
    -2093,
    5290), (782,
    5474, 1955)), 1, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0160 : BasePool := (.node gPool2p8_pool8_part_0158
    gPool2p8_pool8_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0161 : BasePool := (.leaf ⟨((-115, 5750, 1150), (4370, 851,
    -3818), (-3910,
    782, -4301)), 2, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0162 : BasePool := (.leaf ⟨((-115, 5198, -2714), (3910,
    -1955,
    -3910), (-4370, -1886,
    -3427)), 2, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0163 : BasePool := (.node gPool2p8_pool8_part_0161
    gPool2p8_pool8_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0164 : BasePool := (.node gPool2p8_pool8_part_0160
    gPool2p8_pool8_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0165 : BasePool := (.leaf ⟨((-2835, -3570, 3690), (4230,
    765,
    3990),
    (-2910, 4590, 2205)), 0, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0166 : BasePool := (.leaf ⟨((1357, 5474, -1610), (-1610,
    1955,
    5290), (5474,
    -782, 1955)), 3, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0167 : BasePool := (.node gPool2p8_pool8_part_0165
    gPool2p8_pool8_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0168 : BasePool := (.leaf ⟨((-3197, -2254, -4370), (-1610,
    5405, -1610),
    (4646, 322, -3565)), 3, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0169 : BasePool := (.leaf ⟨((3059, 4370, -2438), (1610,
    -3565,
    -4370), (-4738,
    1610, -3059)), 2, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0170 : BasePool := (.node gPool2p8_pool8_part_0168
    gPool2p8_pool8_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0171 : BasePool := (.node gPool2p8_pool8_part_0167
    gPool2p8_pool8_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0172 : BasePool := (.node gPool2p8_pool8_part_0164
    gPool2p8_pool8_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0173 : BasePool := (.leaf ⟨((-5635, -782, -1426), (1610,
    -1955, -5290), (230, -5474, 2093)), 3, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0174 : BasePool := (.leaf ⟨((-115, -5750, -1150), (-4370,
    851,
    -3818), (3910, 782, -4301)), 3, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0175 : BasePool := (.node gPool2p8_pool8_part_0173
    gPool2p8_pool8_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0176 : BasePool := (.leaf ⟨((-3197, -4370, 2254), (-4646,
    3565, 322), (-1610, -1610, -5405)), 1, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0177 : BasePool := (.leaf ⟨((-3565, -3910, 2530), (-4462,
    1955,
    -3266), (1334, -3910, -4163)), 2, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0178 : BasePool := (.node gPool2p8_pool8_part_0176
    gPool2p8_pool8_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0179 : BasePool := (.node gPool2p8_pool8_part_0175
    gPool2p8_pool8_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0180 : BasePool := (.leaf ⟨((3565, 4370, 1610),
    (1610, -3059, 4738), (4370, -2438, -3059)), 4, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0181 : BasePool := (.leaf ⟨((3427, -3910, -2714), (1886,
    -1955, 5198), (-4370, -3910, 115)), 3, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0182 : BasePool := (.node gPool2p8_pool8_part_0180
    gPool2p8_pool8_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0183 : BasePool := (.leaf ⟨((2093, 5290, -1426), (5474,
    -1955, 782), (230, -1610, -5635)), 3, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0184 : BasePool := (.leaf ⟨((-1955, -3910, 3910), (-5198,
    -115,
    -2714), (1886, -4370, -3427)), 3, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0185 : BasePool := (.node gPool2p8_pool8_part_0183
    gPool2p8_pool8_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0186 : BasePool := (.node gPool2p8_pool8_part_0182
    gPool2p8_pool8_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0187 : BasePool := (.node gPool2p8_pool8_part_0179
    gPool2p8_pool8_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0188 : BasePool := (.node gPool2p8_pool8_part_0172
    gPool2p8_pool8_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0189 : BasePool := (.node gPool2p8_pool8_part_0157
    gPool2p8_pool8_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0190 : BasePool := (.leaf ⟨((4097, -3196, -2720), (3740,
    4505,
    340), (1904, -1972, 5185)), 2, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0191 : BasePool := (.leaf ⟨((765,
    5670, -1290), (-3570, 1485, 4410), (4590, 210, 3645)), 0, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0192 : BasePool := (.node gPool2p8_pool8_part_0190
    gPool2p8_pool8_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0193 : BasePool := (.leaf ⟨((-1155,
    -1710, 5490), (3690, -4515, -630), (4410, 3330, 1965)), 0, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0194 : BasePool := (.leaf ⟨((3553, 3400,
    -3196), (-1496, -2975, -4828), (-4420, 3740, -935)), 2, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0195 : BasePool := (.node gPool2p8_pool8_part_0193
    gPool2p8_pool8_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0196 : BasePool := (.node gPool2p8_pool8_part_0192
    gPool2p8_pool8_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0197 : BasePool := (.leaf ⟨((2329, 2380, -4828), (-340,
    -5185,
    -2720), (-5372, 1360, -1921)), 2, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0198 : BasePool := (.leaf ⟨((-5185, 1972, -1904), (340,
    4505,
    3740), (2720, 3196, -4097)), 4, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0199 : BasePool := (.node gPool2p8_pool8_part_0197
    gPool2p8_pool8_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0200 : BasePool := (.leaf ⟨((2975, 4828, -1496), (3740,
    -935,
    4420), (3400, -3196, -3553)), 4, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0201 : BasePool := (.leaf ⟨((-5695, 544, -1292), (-1360,
    -833,
    5644), (340, 5780, 935)), 4, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0202 : BasePool := (.node gPool2p8_pool8_part_0200
    gPool2p8_pool8_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0203 : BasePool := (.node gPool2p8_pool8_part_0199
    gPool2p8_pool8_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0204 : BasePool := (.node gPool2p8_pool8_part_0196
    gPool2p8_pool8_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0205 : BasePool := (.leaf ⟨((-3383, -4760, -544), (-3944,
    3145, -2992), (2720, -1360, -5015)), 2, 2, 0,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0206 : BasePool := (.leaf ⟨((2465, 2380, -4760), (-5236,
    2023,
    -1700), (952, 4964, 2975)), 4, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0207 : BasePool := (.node gPool2p8_pool8_part_0205
    gPool2p8_pool8_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0208 : BasePool := (.leaf ⟨((-935, -3740, 4420), (-4828,
    2975,
    1496), (-3196, -3400, -3553)), 1, 2, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0209 : BasePool := (.leaf ⟨((4505, 3740, -340), (2788,
    -2975,
    4216), (2516, -3400, -4063)), 1, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0210 : BasePool := (.node gPool2p8_pool8_part_0208
    gPool2p8_pool8_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0211 : BasePool := (.node gPool2p8_pool8_part_0207
    gPool2p8_pool8_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0212 : BasePool := (.leaf ⟨((-2023, -2380, 4964), (5236,
    -2465, 952), (1700, 4760, 2975)), 1, 3, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0213 : BasePool := (.leaf ⟨((4097, 2720, 3196), (-1904,
    5185,
    -1972), (-3740, 340, 4505)), 2, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0214 : BasePool := (.node gPool2p8_pool8_part_0212
    gPool2p8_pool8_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0215 : BasePool := (.leaf ⟨((-1155, -4410, 3690), (-5490,
    1965, 630), (-1710, -3330, -4515)), 0, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0216 : BasePool := (.leaf ⟨((5185, -1360, 2380), (-1088,
    -5695, -884), (2516, 340, -5287)), 3, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0217 : BasePool := (.node gPool2p8_pool8_part_0215
    gPool2p8_pool8_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0218 : BasePool := (.node gPool2p8_pool8_part_0214
    gPool2p8_pool8_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0219 : BasePool := (.node gPool2p8_pool8_part_0211
    gPool2p8_pool8_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0220 : BasePool := (.node gPool2p8_pool8_part_0204
    gPool2p8_pool8_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0221 : BasePool := (.leaf ⟨((5715, 870, 990), (-270, 5085,
    -2910), (-1290, 2790,
    4995)), 0, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0222 : BasePool := (.leaf ⟨((1965, 3330, -4410), (-630,
    -4515,
    -3690), (-5490, 1710,
    -1155)), 0, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0223 : BasePool := (.node gPool2p8_pool8_part_0221
    gPool2p8_pool8_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0224 : BasePool := (.leaf ⟨((5735, -340, -1180), (-1220,
    -935,
    -5660), (140, 5780,
    -985)), 1, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0225 : BasePool := (.leaf ⟨((-4385, 3400, 1900), (2600,
    425,
    5240), (2900, 4760, -1825)), 1,
    0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0226 : BasePool := (.node gPool2p8_pool8_part_0224
    gPool2p8_pool8_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0227 : BasePool := (.node gPool2p8_pool8_part_0223
    gPool2p8_pool8_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0228 : BasePool := (.leaf ⟨((-2615, -5000, -1600), (3400,
    -2975, 3740), (-4000, 740,
    4225)), 2, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0229 : BasePool := (.leaf ⟨((4865, 3260, -320), (-1220,
    2335,
    5240), (3040, -4280, 2615)),
    2, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0230 : BasePool := (.node gPool2p8_pool8_part_0228
    gPool2p8_pool8_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0231 : BasePool := (.leaf ⟨((2335, 5240, -1220), (-4280,
    2615,
    3040), (3260, -320, 4865)),
    3, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0232 : BasePool := (.leaf ⟨((4135, 3020, 2860), (-3740,
    935,
    4420), (1820, -4940, 2585)), 3, 0, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0233 : BasePool := (.node gPool2p8_pool8_part_0231
    gPool2p8_pool8_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0234 : BasePool := (.node gPool2p8_pool8_part_0230
    gPool2p8_pool8_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0235 : BasePool := (.node gPool2p8_pool8_part_0227
    gPool2p8_pool8_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0236 : BasePool := (.leaf ⟨((4735, 3460, -80), (-380, 385,
    -5840), (-3440, 4720,
    535)), 1, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0237 : BasePool := (.leaf ⟨((-3175, -3700, -3260), (-4100,
    4135, -700), (2740, 1900,
    -4825)), 2, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0238 : BasePool := (.node gPool2p8_pool8_part_0236
    gPool2p8_pool8_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0239 : BasePool := (.leaf ⟨((-4735, 1760, 2980), (2720,
    5015,
    1360), (-2140, 2480,
    -4865)), 2, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0240 : BasePool := (.leaf ⟨((5185, 2720, 340), (2560,
    -5065,
    1480), (980, -1160, -5665)),
    3, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0241 : BasePool := (.node gPool2p8_pool8_part_0239
    gPool2p8_pool8_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0242 : BasePool := (.node gPool2p8_pool8_part_0238
    gPool2p8_pool8_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0243 : BasePool := (.leaf ⟨((-5705, -1360, -40), (1360,
    -5695,
    -340), (40, -340,
    5855)), 4, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0244 : BasePool := (.leaf ⟨((-4735, 2140, -2720), (2980,
    4865,
    -1360), (1760, -2480,
    -5015)), 4, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0245 : BasePool := (.node gPool2p8_pool8_part_0243
    gPool2p8_pool8_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0246 : BasePool := (.leaf ⟨((3145, 4760, -1360), (-3560,
    1055,
    -4540), (-3440,
    3260, 3455)), 4, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0247 : BasePool := (.leaf ⟨((-2615, -1600, 5000), (-4000,
    4225, -740), (-3400, -3740,
    -2975)), 4, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0248 : BasePool := (.node gPool2p8_pool8_part_0246
    gPool2p8_pool8_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0249 : BasePool := (.node gPool2p8_pool8_part_0245
    gPool2p8_pool8_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0250 : BasePool := (.node gPool2p8_pool8_part_0242
    gPool2p8_pool8_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0251 : BasePool := (.node gPool2p8_pool8_part_0235
    gPool2p8_pool8_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0252 : BasePool := (.node gPool2p8_pool8_part_0220
    gPool2p8_pool8_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0253 : BasePool := (.node gPool2p8_pool8_part_0189
    gPool2p8_pool8_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0254 : BasePool := (.node gPool2p8_pool8_part_0126
    gPool2p8_pool8_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0255 : BasePool := (.leaf ⟨((425,
    3400, -4760), (2600, -4385, -2900), (-5240, -1900, -1825)), 4, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0256 : BasePool := (.leaf ⟨((-3785,
    -4120, 1760), (40, -2335, -5380), (4480, -3460, 1535)), 4, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0257 : BasePool := (.node gPool2p8_pool8_part_0255
    gPool2p8_pool8_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0258 : BasePool := (.leaf ⟨((-1869, -5130, 2142), (3690,
    -2835, -3570), (4158, 210, 4131)), 0, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0259 : BasePool := (.leaf ⟨((3219, -2142, -4410), (-2142,
    4131, -3570), (4410, 3570, 1485)), 0, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0260 : BasePool := (.node gPool2p8_pool8_part_0258
    gPool2p8_pool8_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0261 : BasePool := (.node gPool2p8_pool8_part_0257
    gPool2p8_pool8_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0262 : BasePool := (.leaf ⟨((5427, 1614, 1530), (-210,
    -3645,
    4590), (2214, -4302, -3315)), 0, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0263 : BasePool := (.leaf ⟨((3213, 3366, 3570), (-3690,
    -1155,
    4410), (3234, -4662, 1485)), 0, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0264 : BasePool := (.node gPool2p8_pool8_part_0262
    gPool2p8_pool8_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0265 : BasePool := (.leaf ⟨((-2835, -5130, 210), (-3690,
    1869,
    -4158), (3570, -2142, -4131)), 0, 5, 11,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0266 : BasePool := (.leaf ⟨((-5715, -102, -1314), (1290,
    765,
    -5670), (270, -5814, -723)), 0, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0267 : BasePool := (.node gPool2p8_pool8_part_0265
    gPool2p8_pool8_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0268 : BasePool := (.node gPool2p8_pool8_part_0264
    gPool2p8_pool8_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0269 : BasePool := (.node gPool2p8_pool8_part_0261
    gPool2p8_pool8_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0270 : BasePool := (.leaf ⟨((4865, 3260, 320), (-1220,
    2335,
    -5240), (-3040, 4280, 2615)),
    1, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0271 : BasePool := (.leaf ⟨((-3935, 280, 4340), (-3640,
    -3415,
    -3080), (2380, -4760, 2465)), 2, 0,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0272 : BasePool := (.node gPool2p8_pool8_part_0270
    gPool2p8_pool8_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0273 : BasePool := (.leaf ⟨((-4865, -3040, -1220), (320,
    -2615, 5240), (-3260, 4280, 2335)), 3,
    0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0274 : BasePool := (.leaf ⟨((-935, -2140, 5380), (-5780,
    665,
    -740), (-340, -5420, -2215)), 3, 0, 18,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0275 : BasePool := (.node gPool2p8_pool8_part_0273
    gPool2p8_pool8_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0276 : BasePool := (.node gPool2p8_pool8_part_0272
    gPool2p8_pool8_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0277 : BasePool := (.leaf ⟨((-1055, -4540, 3560), (-3260,
    3455, 3440), (-4760, -1360,
    -3145)), 4, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0278 : BasePool := (.leaf ⟨((2465, 5320, -140), (-4760,
    2135,
    -2680), (-2380, 1240,
    5215)), 4, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0279 : BasePool := (.node gPool2p8_pool8_part_0277
    gPool2p8_pool8_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0280 : BasePool := (.leaf ⟨((-5805, -210, -810), (-318,
    5805,
    774), (774, 810,
    -5757)), 0, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0281 : BasePool := (.leaf ⟨((4707, -3330, 1074), (2574,
    4515,
    2718), (-2370, -1710, 5085)),
    0, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0282 : BasePool := (.node gPool2p8_pool8_part_0280
    gPool2p8_pool8_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0283 : BasePool := (.node gPool2p8_pool8_part_0279
    gPool2p8_pool8_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0284 : BasePool := (.node gPool2p8_pool8_part_0276
    gPool2p8_pool8_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0285 : BasePool := (.node gPool2p8_pool8_part_0269
    gPool2p8_pool8_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0286 : BasePool := (.leaf ⟨((-573, -1386, 5670), (5670,
    -1485,
    210), (1386, 5502, 1485)), 0, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0287 : BasePool := (.leaf ⟨((4125, 2250, 3510), (-3834,
    3987,
    1950),
    (-1638, -3666, 4275)), 0, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0288 : BasePool := (.node gPool2p8_pool8_part_0286
    gPool2p8_pool8_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0289 : BasePool := (.leaf ⟨((-627, -4014, 4230), (-450,
    4275,
    3990),
    (-5814, 102, -765)), 0, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0290 : BasePool := (.leaf ⟨((-2637, -4434, 2790), (3570,
    765,
    4590), (-3834,
    3762, 2355)), 0, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0291 : BasePool := (.node gPool2p8_pool8_part_0289
    gPool2p8_pool8_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0292 : BasePool := (.node gPool2p8_pool8_part_0288
    gPool2p8_pool8_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0293 : BasePool := (.leaf ⟨((-5085, 1962, 2166), (2790,
    1965,
    4770),
    (870, 5166, -2637)), 0, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0294 : BasePool := (.leaf ⟨((1155, 5418, -1926), (3690,
    -2205,
    -3990), (-4410,
    -426, -3843)), 0, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0295 : BasePool := (.node gPool2p8_pool8_part_0293
    gPool2p8_pool8_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0296 : BasePool := (.leaf ⟨((2925, 4914, 1302), (-3150,
    573,
    4914), (3990,
    -3150, 2925)), 0, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0297 : BasePool := (.leaf ⟨((2355, 5346, -522), (5310,
    -2403,
    -654), (-810, -210,
    -5805)), 0, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0298 : BasePool := (.node gPool2p8_pool8_part_0296
    gPool2p8_pool8_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0299 : BasePool := (.node gPool2p8_pool8_part_0295
    gPool2p8_pool8_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0300 : BasePool := (.node gPool2p8_pool8_part_0292
    gPool2p8_pool8_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0301 : BasePool := (.leaf ⟨((-4125, -4158, -306), (-990,
    1395,
    -5610), (4050, -3894, -1683)), 0, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0302 : BasePool := (.leaf ⟨((-4275, -1026, -3882), (450,
    -5757,
    1026), (-3990, 450, 4275)), 0, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0303 : BasePool := (.node gPool2p8_pool8_part_0301
    gPool2p8_pool8_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0304 : BasePool := (.leaf ⟨((3645, -3798, -2586), (4410,
    1965,
    3330), (-1290, -4014, 4077)), 0, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0305 : BasePool := (.leaf ⟨((2335, 3460, -4120), (-5380,
    1535,
    -1760), (40, 4480, 3785)), 2, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0306 : BasePool := (.node gPool2p8_pool8_part_0304
    gPool2p8_pool8_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0307 : BasePool := (.node gPool2p8_pool8_part_0303
    gPool2p8_pool8_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0308 : BasePool := (.leaf ⟨((-1705, -760, 5560), (-2840,
    -4895, -1540), (4840, -3140, 1055)), 2, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0309 : BasePool := (.leaf ⟨((-1855, -3040, 4660), (-2560,
    -3895, -3560), (4940, -3160, -95)), 2, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0310 : BasePool := (.node gPool2p8_pool8_part_0308
    gPool2p8_pool8_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0311 : BasePool := (.leaf ⟨((2905, 3740, 3460), (-2060,
    4505, -3140), (-4660, 340, 3545)), 3, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0312 : BasePool := (.leaf ⟨((4385, 340, -3880), (-1580,
    -5185,
    -2240), (-3560, 2720, -3785)), 3, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0313 : BasePool := (.node gPool2p8_pool8_part_0311
    gPool2p8_pool8_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0314 : BasePool := (.node gPool2p8_pool8_part_0310
    gPool2p8_pool8_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0315 : BasePool := (.node gPool2p8_pool8_part_0307
    gPool2p8_pool8_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0316 : BasePool := (.node gPool2p8_pool8_part_0300
    gPool2p8_pool8_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0317 : BasePool := (.node gPool2p8_pool8_part_0285
    gPool2p8_pool8_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0318 : BasePool := (.leaf ⟨((3411, -4590, -1302), (-4770,
    -3315, -810), (-102, 1530, -5661)), 0, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0319 : BasePool := (.leaf ⟨((-4653, -3570, -54), (654,
    -765,
    -5778), (3510, -4590, 1005)), 0, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0320 : BasePool := (.node gPool2p8_pool8_part_0318
    gPool2p8_pool8_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0321 : BasePool := (.leaf ⟨((-5805, 210, 810), (318, 5805,
    774), (-774, 810, -5757)), 0, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0322 : BasePool := (.leaf ⟨((3651, 4230,
    -1782), (-810, 2835, 5070), (4518, -2910, 2349)), 0, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0323 : BasePool := (.node gPool2p8_pool8_part_0321
    gPool2p8_pool8_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0324 : BasePool := (.node gPool2p8_pool8_part_0320
    gPool2p8_pool8_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0325 : BasePool := (.leaf ⟨((-4947, 1530, 2754), (-54,
    5085,
    -2922), (-3150, -2490, -4275)), 0, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0326 : BasePool := (.leaf ⟨((-5661, 1530, 102), (-630,
    -1965,
    -5490), (-1398, -5310, 2061)), 0, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0327 : BasePool := (.node gPool2p8_pool8_part_0325
    gPool2p8_pool8_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0328 : BasePool := (.leaf ⟨((-1683, -5610, 306), (1194,
    -45,
    5742), (-5490, 1710, 1155)), 0, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0329 : BasePool := (.leaf ⟨((4029, -1530, -3978), (2790,
    5085,
    870), (3222, -2490, 4221)), 0, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0330 : BasePool := (.node gPool2p8_pool8_part_0328
    gPool2p8_pool8_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0331 : BasePool := (.node gPool2p8_pool8_part_0327
    gPool2p8_pool8_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0332 : BasePool := (.node gPool2p8_pool8_part_0324
    gPool2p8_pool8_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0333 : BasePool := (.leaf ⟨((5325, -990, 2250), (-558,
    -5715,
    -1194), (2394, 870, -5283)), 0, 2,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0334 : BasePool := (.leaf ⟨((5571, -630, -1722), (-630,
    4515,
    -3690), (1722, 3690, 4221)), 0, 2, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0335 : BasePool := (.node gPool2p8_pool8_part_0333
    gPool2p8_pool8_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0336 : BasePool := (.leaf ⟨((-1965, -5310, -1530), (2142,
    765,
    -5406), (5094, -2370, 1683)), 0, 3,
    4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0337 : BasePool := (.leaf ⟨((5379, -270, -2322), (270,
    -5715,
    1290), (-2322, -1290, -5229)), 0, 3, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0338 : BasePool := (.node gPool2p8_pool8_part_0336
    gPool2p8_pool8_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0339 : BasePool := (.node gPool2p8_pool8_part_0335
    gPool2p8_pool8_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0340 : BasePool := (.leaf ⟨((-4275, -3990, 450), (3882,
    -4275,
    -1026), (1026, -450, 5757)),
    0, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0341 : BasePool := (.leaf ⟨((5325, -990, -2250), (-558,
    -5715,
    1194), (-2394, -870, -5283)), 0, 3,
    14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0342 : BasePool := (.node gPool2p8_pool8_part_0340
    gPool2p8_pool8_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0343 : BasePool := (.leaf ⟨((-4461, -3402, -1710), (-3798,
    3789, 2370), (-270, 2910, -5085)), 0,
    4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0344 : BasePool := (.leaf ⟨((-2835, 2394, 4542), (-5130,
    -1533, -2394), (210, -5130, 2835)), 0, 5, 6,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0345 : BasePool := (.node gPool2p8_pool8_part_0343
    gPool2p8_pool8_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0346 : BasePool := (.node gPool2p8_pool8_part_0342
    gPool2p8_pool8_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0347 : BasePool := (.node gPool2p8_pool8_part_0339
    gPool2p8_pool8_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0348 : BasePool := (.node gPool2p8_pool8_part_0332
    gPool2p8_pool8_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0349 : BasePool := (.leaf ⟨((-1965, -5490, 630), (5310,
    -2061,
    -1398), (1530,
    102, 5661)), 0, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0350 : BasePool := (.leaf ⟨((3315, 4590, -1530), (3330,
    -819,
    4758), (3510, -3558,
    -3069)), 0, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0351 : BasePool := (.node gPool2p8_pool8_part_0349
    gPool2p8_pool8_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0352 : BasePool := (.leaf ⟨((3315, 2754, -3978), (-3330,
    4797,
    546), (3510, 1950,
    4275)), 0, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0353 : BasePool := (.leaf ⟨((2835, 642, -5094), (-2910,
    4995,
    -990), (4230, 3006, 2733)),
    0, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0354 : BasePool := (.node gPool2p8_pool8_part_0352
    gPool2p8_pool8_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0355 : BasePool := (.node gPool2p8_pool8_part_0351
    gPool2p8_pool8_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0356 : BasePool := (.leaf ⟨((3315, -1530, -4590), (-3510,
    3069, -3558), (3330,
    4758, 819)), 0, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0357 : BasePool := (.leaf ⟨((3315, 3978, -2754), (810,
    2835,
    5070), (4770, -3246,
    1053)), 0, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0358 : BasePool := (.node gPool2p8_pool8_part_0356
    gPool2p8_pool8_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0359 : BasePool := (.leaf ⟨((-4125, -3906, 1458), (-4050,
    3267, -2706), (990, -2910,
    -4995)), 0, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0360 : BasePool := (.leaf ⟨((5805, -654, 522), (-210, 2403,
    5346), (-810, -5310, 2355)), 0,
    6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0361 : BasePool := (.node gPool2p8_pool8_part_0359
    gPool2p8_pool8_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0362 : BasePool := (.node gPool2p8_pool8_part_0358
    gPool2p8_pool8_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0363 : BasePool := (.node gPool2p8_pool8_part_0355
    gPool2p8_pool8_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0364 : BasePool := (.leaf ⟨((-1965, -4410, 3330), (-2790,
    -2259, -4638),
    (4770, -3138, -1341)), 0, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0365 : BasePool := (.leaf ⟨((-1005, -5778, 54), (-4590,
    765,
    -3570), (3510,
    -654, -4653)), 0, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0366 : BasePool := (.node gPool2p8_pool8_part_0364
    gPool2p8_pool8_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0367 : BasePool := (.leaf ⟨((1683, -1530, -5406), (-4806,
    -3315, -558),
    (-2910, 4590, -2205)), 0, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0368 : BasePool := (.leaf ⟨((-4275, -3990, -450), (3882,
    -4275, 1026),
    (-1026, 450, 5757)), 0, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0369 : BasePool := (.node gPool2p8_pool8_part_0367
    gPool2p8_pool8_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0370 : BasePool := (.node gPool2p8_pool8_part_0366
    gPool2p8_pool8_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0371 : BasePool := (.leaf ⟨((2835, 810, -5070), (3978,
    3315,
    2754), (3246, -4770, 1053)), 0, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0372 : BasePool := (.leaf ⟨((4275, -2490, -3150), (2922,
    5085,
    -54),
    (2754, -1530, 4947)), 0, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0373 : BasePool := (.node gPool2p8_pool8_part_0371
    gPool2p8_pool8_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0374 : BasePool := (.leaf ⟨((-5859, -210, -162), (-210,
    1485,
    5670),
    (-162, 5670, -1491)), 0, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0375 : BasePool := (.leaf ⟨((-4995, -2910, -990), (642,
    -2835,
    5094), (-3006,
    4230, 2733)), 0, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0376 : BasePool := (.node gPool2p8_pool8_part_0374
    gPool2p8_pool8_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0377 : BasePool := (.node gPool2p8_pool8_part_0373
    gPool2p8_pool8_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0378 : BasePool := (.node gPool2p8_pool8_part_0370
    gPool2p8_pool8_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0379 : BasePool := (.node gPool2p8_pool8_part_0363
    gPool2p8_pool8_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0380 : BasePool := (.node gPool2p8_pool8_part_0348
    gPool2p8_pool8_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0381 : BasePool := (.node gPool2p8_pool8_part_0317
    gPool2p8_pool8_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0382 : BasePool := (.leaf ⟨((-4077,
    -4014, 1290), (-3330, 1965, -4410), (2586, -3798, -3645)), 0, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0383 : BasePool := (.leaf ⟨((-3069,
    -3558, 3510), (-4758, 819, -3330), (1530, -4590, -3315)), 0, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0384 : BasePool := (.node gPool2p8_pool8_part_0382
    gPool2p8_pool8_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0385 : BasePool := (.leaf ⟨((5379,
    -2322, 270), (-2322, -5229, 1290), (-270, -1290, -5715)), 0, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0386 : BasePool := (.leaf ⟨((4515, 2718,
    2574), (1710, -5085, 2370), (3330, -1074, -4707)), 0, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0387 : BasePool := (.node gPool2p8_pool8_part_0385
    gPool2p8_pool8_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0388 : BasePool := (.node gPool2p8_pool8_part_0384
    gPool2p8_pool8_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0389 : BasePool := (.leaf ⟨((-1631, 3400, 4492), (3592,
    -2975,
    3556), (4340, 3740, -1255)), 1, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0390 : BasePool := (.leaf ⟨((-1313, -5420, 1816), (-3860,
    2215, 3820), (-4216, -340, -4063)), 1, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0391 : BasePool := (.node gPool2p8_pool8_part_0389
    gPool2p8_pool8_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0392 : BasePool := (.leaf ⟨((5303, 80, 2504), (1360, -5015,
    -2720), (2104, 3040, -4553)), 1, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0393 : BasePool := (.leaf ⟨((3671, 3560, -2872), (-4328,
    3895,
    -704), (1480, 2560, 5065)), 1, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0394 : BasePool := (.node gPool2p8_pool8_part_0392
    gPool2p8_pool8_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0395 : BasePool := (.node gPool2p8_pool8_part_0391
    gPool2p8_pool8_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0396 : BasePool := (.node gPool2p8_pool8_part_0388
    gPool2p8_pool8_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0397 : BasePool := (.leaf ⟨((5735, 740, 980), (-476, -2975,
    5032), (1132, -5000, -2849)), 1, 2, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0398 : BasePool := (.leaf ⟨((-3815, 1540, 4180), (1276,
    -4895,
    2968), (4268, 2840, 2849)), 1, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0399 : BasePool := (.node gPool2p8_pool8_part_0397
    gPool2p8_pool8_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0400 : BasePool := (.leaf ⟨((5185, 1360, 2380), (224, 4865,
    -3268), (-2732, 2980, 4249)), 1, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0401 : BasePool := (.leaf ⟨((-4385, -3860, 520), (1684,
    -2585,
    -4988), (3512, -3580, 3041)), 1, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0402 : BasePool := (.node gPool2p8_pool8_part_0400
    gPool2p8_pool8_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0403 : BasePool := (.node gPool2p8_pool8_part_0399
    gPool2p8_pool8_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0404 : BasePool := (.leaf ⟨((4825, 2740, 1900), (-2516,
    5185,
    -1088), (-2188, 80, 5441)), 1, 2, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0405 : BasePool := (.leaf ⟨((-4327, 980, 3836), (2380,
    5185,
    1360), (-3164, 2560, -4223)), 1, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0406 : BasePool := (.node gPool2p8_pool8_part_0404
    gPool2p8_pool8_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0407 : BasePool := (.leaf ⟨((1055, 3140, -4840), (3524,
    3545,
    3068), (4568, -3460, -1249)), 1, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0408 : BasePool := (.leaf ⟨((1193, 5000, -2824), (1160,
    2615,
    5120), (5624, -1600, -457)), 1, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0409 : BasePool := (.node gPool2p8_pool8_part_0407
    gPool2p8_pool8_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0410 : BasePool := (.node gPool2p8_pool8_part_0406
    gPool2p8_pool8_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0411 : BasePool := (.node gPool2p8_pool8_part_0403
    gPool2p8_pool8_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0412 : BasePool := (.node gPool2p8_pool8_part_0396
    gPool2p8_pool8_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0413 : BasePool := (.leaf ⟨((-4097, -3740, -1904), (-1540,
    3815, -4180), (3904,
    -2420, -3647)), 1, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0414 : BasePool := (.leaf ⟨((2719, 220, -5192), (-4708,
    2585,
    -2356), (2200, 5260,
    1375)), 1, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0415 : BasePool := (.node gPool2p8_pool8_part_0413
    gPool2p8_pool8_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0416 : BasePool := (.leaf ⟨((-2585, -3860, 3580), (-1684,
    4385, 3512), (-4988, 520,
    -3041)), 1, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0417 : BasePool := (.leaf ⟨((2329, 340, -5372), (-4372,
    -3295,
    -2104), (-3140, 4840,
    -1055)), 1, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0418 : BasePool := (.node gPool2p8_pool8_part_0416
    gPool2p8_pool8_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0419 : BasePool := (.node gPool2p8_pool8_part_0415
    gPool2p8_pool8_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0420 : BasePool := (.leaf ⟨((5185, -1460, 2320), (-2516,
    -4505, 2788),
    (1088, -3460, -4609)), 1, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0421 : BasePool := (.leaf ⟨((-5695, 1040, -940), (544,
    -1985,
    -5492),
    (-1292, -5420, 1831)), 1, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0422 : BasePool := (.node gPool2p8_pool8_part_0420
    gPool2p8_pool8_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0423 : BasePool := (.leaf ⟨((-4169, 2992, -2840), (1040,
    -3145,
    -4840), (-3992, -3944, 1705)), 1, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0424 : BasePool := (.leaf ⟨((-535, -4720, 3440), (-3568,
    2999,
    3560), (-4624, -1768, -3145)), 1, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0425 : BasePool := (.node gPool2p8_pool8_part_0423
    gPool2p8_pool8_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0426 : BasePool := (.node gPool2p8_pool8_part_0422
    gPool2p8_pool8_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0427 : BasePool := (.node gPool2p8_pool8_part_0419
    gPool2p8_pool8_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0428 : BasePool := (.leaf ⟨((-4057, -3124,
    -2860), (3476, -193, -4720), (2420, -4960, 1985)), 1, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0429 : BasePool := (.leaf ⟨((2023, 5236, -1700),
    (-4436, 2623, 2800), (3260, 320, 4865)), 1, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0430 : BasePool := (.node gPool2p8_pool8_part_0428
    gPool2p8_pool8_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0431 : BasePool := (.leaf ⟨((-2273, -536, 5380),
    (-2936, 5023, -740), (-4540, -2980, -2215)), 1, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0432 : BasePool := (.leaf ⟨((-5087, -584, 2860),
    (-2216, 4513, -3020), (-1900, -3700, -4135)), 1, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0433 : BasePool := (.node gPool2p8_pool8_part_0431
    gPool2p8_pool8_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0434 : BasePool := (.node gPool2p8_pool8_part_0430
    gPool2p8_pool8_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0435 : BasePool := (.leaf ⟨((-3175,
    -3700, 3260), (-4652, 961, -3440), (1636, -4448, -3455)), 1, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0436 : BasePool := (.leaf ⟨((2335, 4120,
    3460), (4328, -3679, 1460), (3196, 1972, -4505)), 1, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0437 : BasePool := (.node gPool2p8_pool8_part_0435
    gPool2p8_pool8_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0438 : BasePool := (.leaf ⟨((-2615, 1720,
    4960), (-4792, 1481, -3040), (-2144, -5408, 745)), 1, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0439 : BasePool := (.leaf ⟨((2303, 4496,
    -2980), (1504, -3647, -4340), (-5180, 940, -2585)), 1, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0440 : BasePool := (.node gPool2p8_pool8_part_0438
    gPool2p8_pool8_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0441 : BasePool := (.node gPool2p8_pool8_part_0437
    gPool2p8_pool8_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0442 : BasePool := (.node gPool2p8_pool8_part_0434
    gPool2p8_pool8_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0443 : BasePool := (.node gPool2p8_pool8_part_0427
    gPool2p8_pool8_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0444 : BasePool := (.node gPool2p8_pool8_part_0412
    gPool2p8_pool8_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0445 : BasePool := (.leaf ⟨((1055, 1496, -5572), (-4760,
    -2975, -1700), (-3260, 4828, 679)), 1, 5,
    3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0446 : BasePool := (.leaf ⟨((-5185, 2720, -340), (-2320,
    -3967, 3644), (1460, 3356, 4583)), 1, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0447 : BasePool := (.node gPool2p8_pool8_part_0445
    gPool2p8_pool8_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0448 : BasePool := (.leaf ⟨((-2585, -4340, 2980), (-940,
    3647,
    4496), (-5180, 1504, -2303)), 1, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0449 : BasePool := (.leaf ⟨((-4865, 2212, 2416), (1220,
    -2791,
    5012), (3040, 4660, 1855)), 1, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0450 : BasePool := (.node gPool2p8_pool8_part_0448
    gPool2p8_pool8_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0451 : BasePool := (.node gPool2p8_pool8_part_0447
    gPool2p8_pool8_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0452 : BasePool := (.leaf ⟨((-2665, 1040, 5120), (1040,
    -5527,
    1664), (5120, 1664, 2327)), 1, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0453 : BasePool := (.leaf ⟨((2945, 5072, -4), (-4960, 2879,
    -1228), (-1060, 620, 5735)), 1, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0454 : BasePool := (.node gPool2p8_pool8_part_0452
    gPool2p8_pool8_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0455 : BasePool := (.leaf ⟨((3415, 3640, -3080), (-3640,
    -457,
    -4576), (-3080, 4576, 1993)), 1, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0456 : BasePool := (.leaf ⟨((1225, 5728, -296), (-5600,
    1129,
    -1328), (-1240, 560, 5705)), 1, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0457 : BasePool := (.node gPool2p8_pool8_part_0455
    gPool2p8_pool8_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0458 : BasePool := (.node gPool2p8_pool8_part_0454
    gPool2p8_pool8_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0459 : BasePool := (.node gPool2p8_pool8_part_0451
    gPool2p8_pool8_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0460 : BasePool := (.leaf ⟨((5665, -1160, -980), (1160,
    863,
    5684), (-980, -5684, 1063)), 1, 5, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0461 : BasePool := (.leaf ⟨((-4865, 700, -3200), (2980,
    -1433,
    -4844), (-1360, -5644, 833)), 1, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0462 : BasePool := (.node gPool2p8_pool8_part_0460
    gPool2p8_pool8_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0463 : BasePool := (.leaf ⟨((4505, -1972, -3196), (2060,
    5471,
    -472), (3140, -760, 4895)), 1, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0464 : BasePool := (.leaf ⟨((3145, 4888, 784), (-4760,
    3241,
    -1112), (-1360, -40, 5705)), 1, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0465 : BasePool := (.node gPool2p8_pool8_part_0463
    gPool2p8_pool8_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0466 : BasePool := (.node gPool2p8_pool8_part_0462
    gPool2p8_pool8_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0467 : BasePool := (.leaf ⟨((5185, -1460, 2320), (340,
    -4583,
    -3644), (2720, 3356, -3967)), 1, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0468 : BasePool := (.leaf ⟨((5015, -3040, 80), (-2720,
    -4553,
    -2504), (1360, 2104, -5303)), 1, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0469 : BasePool := (.node gPool2p8_pool8_part_0467
    gPool2p8_pool8_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0470 : BasePool := (.leaf ⟨((-4505, -1892, 3244), (3740,
    -2719, 3608), (340, 4840, 3295)), 1, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0471 : BasePool := (.leaf ⟨((-2665, -4624, 2432), (1040,
    -3145, -4840), (5120, -1768, 2249)), 1, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0472 : BasePool := (.node gPool2p8_pool8_part_0470
    gPool2p8_pool8_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0473 : BasePool := (.node gPool2p8_pool8_part_0469
    gPool2p8_pool8_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0474 : BasePool := (.node gPool2p8_pool8_part_0466
    gPool2p8_pool8_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0475 : BasePool := (.node gPool2p8_pool8_part_0459
    gPool2p8_pool8_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0476 : BasePool := (.leaf ⟨((1895, 5372, -1396), (5540,
    -1921,
    128), (-340, -1360,
    -5695)), 1, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0477 : BasePool := (.leaf ⟨((-2585, -1508, 5044), (4420,
    2431,
    2992), (-2860, 5120, 65)),
    1, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0478 : BasePool := (.node gPool2p8_pool8_part_0476
    gPool2p8_pool8_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0479 : BasePool := (.leaf ⟨((-5215, 1160, 2420), (2680,
    2527,
    4564), (-140, 5164, -2777)),
    1, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0480 : BasePool := (.leaf ⟨((-4385, -2600, -2900), (520,
    3937,
    -4316), (3860, -3484, -2713)), 1,
    6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0481 : BasePool := (.node gPool2p8_pool8_part_0479
    gPool2p8_pool8_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0482 : BasePool := (.node gPool2p8_pool8_part_0478
    gPool2p8_pool8_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0483 : BasePool := (.leaf ⟨((-1985, -1424, 5332), (-4960,
    2945, -1060), (-2420, -4868,
    -2201)), 1, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0484 : BasePool := (.leaf ⟨((1375, 1396, -5528), (2740,
    4825,
    1900), (5000, -3028, 479)),
    1, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0485 : BasePool := (.node gPool2p8_pool8_part_0483
    gPool2p8_pool8_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0486 : BasePool := (.leaf ⟨((-2905, -5068, 524), (4660,
    -2399,
    2632), (-2060, 1720, 5215)),
    1, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0487 : BasePool := (.leaf ⟨((1985, 1040, -5420), (544,
    5695,
    1292), (5492, -940, 1831)), 2, 2, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0488 : BasePool := (.node gPool2p8_pool8_part_0486
    gPool2p8_pool8_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0489 : BasePool := (.node gPool2p8_pool8_part_0485
    gPool2p8_pool8_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0490 : BasePool := (.node gPool2p8_pool8_part_0482
    gPool2p8_pool8_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0491 : BasePool := (.leaf ⟨((-3145, -1360, -4760), (784,
    -5705, 1112), (-4888, -40,
    3241)), 2, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0492 : BasePool := (.leaf ⟨((-5719, -1240, -392), (-1192,
    5705, -656), (520, -560, -5815)),
    2, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0493 : BasePool := (.node gPool2p8_pool8_part_0491
    gPool2p8_pool8_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0494 : BasePool := (.leaf ⟨((2303, 5180, 1504), (-2980,
    2585,
    -4340), (-4496, 940, 3647)),
    2, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0495 : BasePool := (.leaf ⟨((-2585, -3860, -3580), (-1684,
    4385, -3512), (4988, -520, -3041)), 2, 2,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0496 : BasePool := (.node gPool2p8_pool8_part_0494
    gPool2p8_pool8_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0497 : BasePool := (.node gPool2p8_pool8_part_0493
    gPool2p8_pool8_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0498 : BasePool := (.leaf ⟨((-1535, -5360, 1820), (4576,
    -65,
    3668), (-3332, 2380,
    4199)), 2, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0499 : BasePool := (.leaf ⟨((-5735, 1060, 620), (4, -2945,
    5072), (1228, 4960, 2879)), 2,
    2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0500 : BasePool := (.node gPool2p8_pool8_part_0498
    gPool2p8_pool8_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0501 : BasePool := (.leaf ⟨((5593, -1220, -1276), (1700,
    4865,
    2800), (476, -3040, 4993)), 2,
    2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0502 : BasePool := (.leaf ⟨((4639, 3400, 1148), (952,
    -2975,
    4964), (3460, -3740, -2905)), 2, 3, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0503 : BasePool := (.node gPool2p8_pool8_part_0501
    gPool2p8_pool8_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0504 : BasePool := (.node gPool2p8_pool8_part_0500
    gPool2p8_pool8_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0505 : BasePool := (.node gPool2p8_pool8_part_0497
    gPool2p8_pool8_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0506 : BasePool := (.node gPool2p8_pool8_part_0490
    gPool2p8_pool8_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0507 : BasePool := (.node gPool2p8_pool8_part_0475
    gPool2p8_pool8_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0508 : BasePool := (.node gPool2p8_pool8_part_0444
    gPool2p8_pool8_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0509 : BasePool := (.node gPool2p8_pool8_part_0381
    gPool2p8_pool8_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p8_pool8_part_0510 : BasePool := (.node gPool2p8_pool8_part_0254
    gPool2p8_pool8_part_0509)

/-- Generated certificate root. -/
noncomputable def pool8 : BasePool := gPool2p8_pool8_part_0510

theorem pool8_ok : poolValid 17 23 dirs17 dirs23 pool8 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
