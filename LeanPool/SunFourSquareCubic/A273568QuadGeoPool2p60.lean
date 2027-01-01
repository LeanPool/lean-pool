/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p60 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool60` for the quad geo pool2p60 case. -/
noncomputable abbrev gPool2p60_pool60_part_0000 : BasePool := (.leaf ⟨((-4297, 3304, 2240), (3304,
    1097, 4720), (2240, 4720, -2665)), 3, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0001 : BasePool := (.leaf ⟨((863, -1160, -5684), (1160,
    5665,
    -980), (5684, -980, 1063)), 4, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0002 : BasePool := (.node gPool2p60_pool60_part_0000
    gPool2p60_pool60_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0003 : BasePool := (.leaf ⟨((1865, 3272, 4496), (-1480,
    -4279,
    3728), (5360, -2320, -535)), 1, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0004 : BasePool := (.leaf ⟨((-3545, 4652, 436), (-340,
    289,
    -5848),
    (-4660, -3560, 95)), 3, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0005 : BasePool := (.node gPool2p60_pool60_part_0003
    gPool2p60_pool60_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0006 : BasePool := (.node gPool2p60_pool60_part_0002
    gPool2p60_pool60_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0007 : BasePool := (.leaf ⟨((-1249, 3460, -4568), (3068,
    -3545, -3524), (-4840, -3140, -1055)), 4, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0008 : BasePool := (.leaf ⟨((-4033, 4144, -980), (4256,
    3967, -740), (140, -1220, -5735)), 4, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0009 : BasePool := (.node gPool2p60_pool60_part_0007
    gPool2p60_pool60_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0010 : BasePool := (.leaf ⟨((2465, -3080, -4340), (-952,
    -4961, 2980), (-5236, -548, -2585)), 4, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0011 : BasePool := (.leaf ⟨((-1631, -392, 5620), (-5560,
    1055, -1540), (-908, -5756, -665)), 1, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0012 : BasePool := (.node gPool2p60_pool60_part_0010
    gPool2p60_pool60_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0013 : BasePool := (.node gPool2p60_pool60_part_0009
    gPool2p60_pool60_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0014 : BasePool := (.node gPool2p60_pool60_part_0006
    gPool2p60_pool60_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0015 : BasePool := (.leaf ⟨((4505,
    -2788, 2516), (3140, 641, -4912), (2060, 5120, 1985)), 1, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0016 : BasePool := (.leaf ⟨((1855, -4940,
    -2560), (-5228, -2471, 980), (-1904, 1972, -5185)), 2, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0017 : BasePool := (.node gPool2p60_pool60_part_0015
    gPool2p60_pool60_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0018 : BasePool := (.leaf ⟨((257, 1724,
    -5600), (476, -5593, -1700), (-5840, -380, -385)), 2, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0019 : BasePool := (.leaf ⟨((-385, 380, -5840),
    (-5852, -89, 380), (-64, 5852, 385)), 2, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0020 : BasePool := (.node gPool2p60_pool60_part_0018
    gPool2p60_pool60_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0021 : BasePool := (.node gPool2p60_pool60_part_0017
    gPool2p60_pool60_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0022 : BasePool := (.leaf ⟨((95, -3160,
    -4940), (1592, 4769, -3020), (5644, -1292, 935)), 2, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0023 : BasePool := (.leaf ⟨((535, -80, 5840),
    (1712, 5609, -80), (-5584, 1712, 535)), 2, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0024 : BasePool := (.node gPool2p60_pool60_part_0022
    gPool2p60_pool60_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0025 : BasePool := (.leaf ⟨((3935, -2380, 3640),
    (2380, 5287, 884), (-3640, 884, 4513)), 2, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0026 : BasePool := (.leaf ⟨((5215, -1496, 2228), (1240,
    -2975, -4900), (2380, 4828, -2329)), 2, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0027 : BasePool := (.node gPool2p60_pool60_part_0025
    gPool2p60_pool60_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0028 : BasePool := (.node gPool2p60_pool60_part_0024
    gPool2p60_pool60_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0029 : BasePool := (.node gPool2p60_pool60_part_0021
    gPool2p60_pool60_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0030 : BasePool := (.node gPool2p60_pool60_part_0014
    gPool2p60_pool60_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0031 : BasePool := (.leaf ⟨((-665, 5068, 2876), (-5420,
    -1601, 1568), (2140, -2480, 4865)), 2, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0032 : BasePool := (.leaf ⟨((5185, -1360, 2380), (-2144,
    -5185, 1708), (1708, -2380, -5081)), 3, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0033 : BasePool := (.node gPool2p60_pool60_part_0031
    gPool2p60_pool60_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0034 : BasePool := (.leaf ⟨((5303, -80, 2504), (-1360,
    -5015, 2720), (2104, -3040, -4553)), 3, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0035 : BasePool := (.leaf ⟨((745, -3040, 4960), (-544,
    -5015, -2992), (5792, -80, -919)), 3, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0036 : BasePool := (.node gPool2p60_pool60_part_0034
    gPool2p60_pool60_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0037 : BasePool := (.node gPool2p60_pool60_part_0033
    gPool2p60_pool60_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0038 : BasePool := (.leaf ⟨((-3913, -4016, -1720), (2416,
    -3913, 3640), (-3640, 1720, 4265)), 3, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0039 : BasePool := (.leaf ⟨((2215, -3820, -3860), (340,
    -4063, 4216), (-5420, -1816, -1313)), 3, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0040 : BasePool := (.node gPool2p60_pool60_part_0038
    gPool2p60_pool60_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0041 : BasePool := (.leaf ⟨((-3553, 760, -4604), (3400,
    4385, -1900), (3196, -3820, -3097)), 4, 2, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0042 : BasePool := (.leaf ⟨((3241, -40, -4888), (-1112,
    5705, -784), (4760, 1360, 3145)), 4, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0043 : BasePool := (.node gPool2p60_pool60_part_0041
    gPool2p60_pool60_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0044 : BasePool := (.node gPool2p60_pool60_part_0040
    gPool2p60_pool60_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0045 : BasePool := (.node gPool2p60_pool60_part_0037
    gPool2p60_pool60_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0046 : BasePool := (.leaf ⟨((-1055, 3140, -4840), (5372,
    2329, 340), (2104, -4372, -3295)),
    4, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0047 : BasePool := (.leaf ⟨((4735, 2368, 2524), (-80,
    4351,
    -3932), (-3460, 3140, 3545)), 1, 5, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0048 : BasePool := (.node gPool2p60_pool60_part_0046
    gPool2p60_pool60_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0049 : BasePool := (.leaf ⟨((5665, 1160, -980), (-1160,
    863,
    -5684), (-980, 5684, 1063)), 3, 6, 11,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0050 : BasePool := (.leaf ⟨((-935, 5764, -548), (-3740,
    -1025, -4400), (-4420, -352, 3839)), 1, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0051 : BasePool := (.node gPool2p60_pool60_part_0049
    gPool2p60_pool60_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0052 : BasePool := (.node gPool2p60_pool60_part_0048
    gPool2p60_pool60_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0053 : BasePool := (.leaf ⟨((-4385, 760, -3820), (2776,
    -3425, -3868), (-2732, -4700, 2201)), 2, 3,
    6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0054 : BasePool := (.leaf ⟨((1865, -3272, 4496), (1480,
    -4279, -3728), (5360, 2320, -535)), 3, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0055 : BasePool := (.node gPool2p60_pool60_part_0053
    gPool2p60_pool60_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0056 : BasePool := (.leaf ⟨((1025, 1760, 5500), (-5456,
    -1535, 1508), (1892, -5380, 1369)), 2, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0057 : BasePool := (.leaf ⟨((-3169, -4708, -1480), (1180,
    985, -5660), (4792, -3356, 415)), 1, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0058 : BasePool := (.node gPool2p60_pool60_part_0056
    gPool2p60_pool60_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0059 : BasePool := (.node gPool2p60_pool60_part_0055
    gPool2p60_pool60_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0060 : BasePool := (.node gPool2p60_pool60_part_0052
    gPool2p60_pool60_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0061 : BasePool := (.node gPool2p60_pool60_part_0045
    gPool2p60_pool60_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0062 : BasePool := (.node gPool2p60_pool60_part_0030
    gPool2p60_pool60_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0063 : BasePool := (.leaf ⟨((863, 1160, -5684), (-1160,
    5665, 980), (5684,
    980, 1063)), 2, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0064 : BasePool := (.leaf ⟨((-3679, 1972, 4120), (-1460,
    4505, -3460), (-4328, -3196,
    -2335)), 4, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0065 : BasePool := (.node gPool2p60_pool60_part_0063
    gPool2p60_pool60_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0066 : BasePool := (.leaf ⟨((-935, 548, -5764), (4420,
    3839,
    -352), (3740, -4400,
    -1025)), 4, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0067 : BasePool := (.leaf ⟨((-3145, 4840, -1040), (-4760,
    -3295, -940), (-1360, 340,
    5695)), 4, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0068 : BasePool := (.node gPool2p60_pool60_part_0066
    gPool2p60_pool60_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0069 : BasePool := (.node gPool2p60_pool60_part_0065
    gPool2p60_pool60_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0070 : BasePool := (.leaf ⟨((5805, -318, 774), (-210,
    -5805,
    -810), (810,
    774, -5757)), 0, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0071 : BasePool := (.leaf ⟨((-5085, -2790, 870), (-1962,
    1965, -5166), (2166, -4770,
    -2637)), 0, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0072 : BasePool := (.node gPool2p60_pool60_part_0070
    gPool2p60_pool60_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0073 : BasePool := (.leaf ⟨((-4961, 952, 2980), (3080,
    2465,
    4340), (-548, 5236,
    -2585)), 1, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0074 : BasePool := (.leaf ⟨((-4001, -2168, 3700), (4280,
    -2335, 3260), (268, 4924, 3175)),
    1, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0075 : BasePool := (.node gPool2p60_pool60_part_0073
    gPool2p60_pool60_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0076 : BasePool := (.node gPool2p60_pool60_part_0072
    gPool2p60_pool60_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0077 : BasePool := (.node gPool2p60_pool60_part_0069
    gPool2p60_pool60_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0078 : BasePool := (.leaf ⟨((-799, 5768, -700), (4760,
    1055,
    3260), (3332,
    -124, -4825)), 1, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0079 : BasePool := (.leaf ⟨((4415, -2740, 2720), (-1004,
    3175, 4828), (-3728, -4100,
    1921)), 1, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0080 : BasePool := (.node gPool2p60_pool60_part_0078
    gPool2p60_pool60_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0081 : BasePool := (.leaf ⟨((95, -436, -5848), (4660,
    -3545,
    340), (-3560, -4652,
    289)), 1, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0082 : BasePool := (.leaf ⟨((-2335, 5240, 1220), (40,
    -1313,
    5716), (5380, 2284, 487)), 1, 5,
    7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0083 : BasePool := (.node gPool2p60_pool60_part_0081
    gPool2p60_pool60_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0084 : BasePool := (.node gPool2p60_pool60_part_0080
    gPool2p60_pool60_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0085 : BasePool := (.leaf ⟨((-1055, 5764, -248), (-4540,
    -985, -3580), (-3560, -452,
    4639)), 1, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0086 : BasePool := (.leaf ⟨((-2975, 4444, -2408), (3740,
    3815, 2420), (3400, -308, -4769)),
    1, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0087 : BasePool := (.node gPool2p60_pool60_part_0085
    gPool2p60_pool60_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0088 : BasePool := (.leaf ⟨((-865, 4580, 3560), (4700,
    2663,
    -2284), (-3400, 2516,
    -4063)), 1, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0089 : BasePool := (.leaf ⟨((-1855, 5012, -2416), (-4660,
    -2791, -2212), (-3040, 1220,
    4865)), 1, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0090 : BasePool := (.node gPool2p60_pool60_part_0088
    gPool2p60_pool60_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0091 : BasePool := (.node gPool2p60_pool60_part_0087
    gPool2p60_pool60_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0092 : BasePool := (.node gPool2p60_pool60_part_0084
    gPool2p60_pool60_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0093 : BasePool := (.node gPool2p60_pool60_part_0077
    gPool2p60_pool60_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0094 : BasePool := (.leaf ⟨((5185, 2320, -1460), (2720,
    -3967, 3356), (340, -3644, -4583)), 1, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0095 : BasePool := (.leaf ⟨((5695, 544, -1292), (-1360,
    3455,
    -4540), (340, 4708, 3481)), 1, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0096 : BasePool := (.node gPool2p60_pool60_part_0094
    gPool2p60_pool60_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0097 : BasePool := (.leaf ⟨((-3553, 1496, 4420), (-4504,
    353,
    -3740), (-1220, -5660, 935)), 2, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0098 : BasePool := (.leaf ⟨((-2729, -2072, 4760), (-4760,
    3145,
    -1360), (-2072, -4496, -3145)), 2, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0099 : BasePool := (.node gPool2p60_pool60_part_0097
    gPool2p60_pool60_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0100 : BasePool := (.node gPool2p60_pool60_part_0096
    gPool2p60_pool60_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0101 : BasePool := (.leaf ⟨((2465, -5236, 952),
    (-140, 985, 5780), (-5320, -2452, 289)), 2, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0102 : BasePool := (.leaf ⟨((2335, -4280, 3260), (-4120,
    863, 4084), (-3460, -3916, -2663)), 2, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0103 : BasePool := (.node gPool2p60_pool60_part_0101
    gPool2p60_pool60_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0104 : BasePool := (.leaf ⟨((2945, 1424, -4868),
    (-4960, 1985, -2420), (1060, 5332, 2201)), 2, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0105 : BasePool := (.leaf ⟨((2465, -2380, -4760),
    (-4340, 2137, -3316), (3080, 4916, -863)), 2, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0106 : BasePool := (.node gPool2p60_pool60_part_0104
    gPool2p60_pool60_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0107 : BasePool := (.node gPool2p60_pool60_part_0103
    gPool2p60_pool60_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0108 : BasePool := (.node gPool2p60_pool60_part_0100
    gPool2p60_pool60_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0109 : BasePool := (.leaf ⟨((4553, 2104, -3040), (-2504,
    5303, -80), (2720, 1360, 5015)), 3, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0110 : BasePool := (.leaf ⟨((4777,
    -3064, 1480), (136, -2377, -5360), (3400, 4400, -1865)), 3, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0111 : BasePool := (.node gPool2p60_pool60_part_0109
    gPool2p60_pool60_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0112 : BasePool := (.leaf ⟨((1313, -3860, -4216), (5420,
    2215, -340), (1816, -3820, 4063)), 3, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0113 : BasePool := (.leaf ⟨((3175,
    -2740, -4100), (4916, 1375, 2888), (-388, -5000, 3041)), 3, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0114 : BasePool := (.node gPool2p60_pool60_part_0112
    gPool2p60_pool60_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0115 : BasePool := (.node gPool2p60_pool60_part_0111
    gPool2p60_pool60_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0116 : BasePool := (.leaf ⟨((1369, -5500, -1508), (-1892,
    1025, -5456), (5380, 1760, -1535)), 3, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0117 : BasePool := (.leaf ⟨((3145, -1360, -4760), (-4496,
    -3145, -2072), (-2072, 4760, -2729)), 3, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0118 : BasePool := (.node gPool2p60_pool60_part_0116
    gPool2p60_pool60_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0119 : BasePool := (.leaf ⟨((3479, -3200, -3472), (-128,
    -4375, 3904), (-4720, -2240, -2665)), 3, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0120 : BasePool := (.leaf ⟨((-4865, -2416, 2212), (3040,
    -1855, 4660), (-1220, 5012, 2791)), 3, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0121 : BasePool := (.node gPool2p60_pool60_part_0119
    gPool2p60_pool60_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0122 : BasePool := (.node gPool2p60_pool60_part_0118
    gPool2p60_pool60_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0123 : BasePool := (.node gPool2p60_pool60_part_0115
    gPool2p60_pool60_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0124 : BasePool := (.node gPool2p60_pool60_part_0108
    gPool2p60_pool60_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0125 : BasePool := (.node gPool2p60_pool60_part_0093
    gPool2p60_pool60_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0126 : BasePool := (.node gPool2p60_pool60_part_0062
    gPool2p60_pool60_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0127 : BasePool := (.leaf ⟨((5705, -1064, 848), (-40,
    -3785,
    -4480),
    (1360, 4352, -3689)), 3, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0128 : BasePool := (.leaf ⟨((5215, 1496, -2228), (-1240,
    -2975, -4900),
    (-2380, 4828, -2329)), 3, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0129 : BasePool := (.node gPool2p60_pool60_part_0127
    gPool2p60_pool60_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0130 : BasePool := (.leaf ⟨((-2585, 4340, 2980), (940,
    3647,
    -4496),
    (-5180, -1504, -2303)), 3, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0131 : BasePool := (.leaf ⟨((-5185, -2720, -340), (2320,
    -3967, -3644),
    (1460, -3356, 4583)), 3, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0132 : BasePool := (.node gPool2p60_pool60_part_0130
    gPool2p60_pool60_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0133 : BasePool := (.node gPool2p60_pool60_part_0129
    gPool2p60_pool60_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0134 : BasePool := (.leaf ⟨((3145, -4888, 784), (4760,
    3241,
    1112), (-1360, 40, 5705)), 3, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0135 : BasePool := (.leaf ⟨((2111, -752, -5420), (-2720,
    -5185, -340),
    (-4748, 2636, -2215)), 4, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0136 : BasePool := (.node gPool2p60_pool60_part_0134
    gPool2p60_pool60_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0137 : BasePool := (.leaf ⟨((-2905, 4660, -2060), (5068,
    2399,
    -1720), (-524, -2632, -5215)), 4, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0138 : BasePool := (.leaf ⟨((-3169, 1480, 4708), (-4792,
    415,
    -3356), (-1180, -5660, 985)), 4, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0139 : BasePool := (.node gPool2p60_pool60_part_0137
    gPool2p60_pool60_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0140 : BasePool := (.node gPool2p60_pool60_part_0136
    gPool2p60_pool60_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0141 : BasePool := (.node gPool2p60_pool60_part_0133
    gPool2p60_pool60_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0142 : BasePool := (.leaf ⟨((4249, 1700,
    3668), (-3932, 2975, 3176), (-940, -4760, 3295)), 4, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0143 : BasePool := (.leaf ⟨((5665, -1480, -340),
    (1480, 5087, 2516), (-340, -2516, 5287)), 4, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0144 : BasePool := (.node gPool2p60_pool60_part_0142
    gPool2p60_pool60_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0145 : BasePool := (.leaf ⟨((4505, 1972, 3196),
    (-1460, -3679, 4328), (3460, -4120, -2335)), 4, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0146 : BasePool := (.leaf ⟨((1985, -5120, -2060),
    (1040, 2497, -5204), (5420, 1396, 1753)), 4, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0147 : BasePool := (.node gPool2p60_pool60_part_0145
    gPool2p60_pool60_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0148 : BasePool := (.node gPool2p60_pool60_part_0144
    gPool2p60_pool60_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0149 : BasePool := (.leaf ⟨((4385, -3860,
    520), (2900, 2713, -4316), (2600, 3484, 3937)), 4, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0150 : BasePool := (.leaf ⟨((1375, -5644, -808),
    (-5260, -935, -2420), (2200, 1292, -5281)), 4, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0151 : BasePool := (.node gPool2p60_pool60_part_0149
    gPool2p60_pool60_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0152 : BasePool := (.leaf ⟨((3415, -4648, 1064),
    (280, -1111, -5752), (4760, 3400, -425)), 4, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0153 : BasePool := (.leaf ⟨((1225, -5224, -2368), (-4760,
    425, -3400), (3200, 2632, -4151)), 4, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0154 : BasePool := (.node gPool2p60_pool60_part_0152
    gPool2p60_pool60_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0155 : BasePool := (.node gPool2p60_pool60_part_0151
    gPool2p60_pool60_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0156 : BasePool := (.node gPool2p60_pool60_part_0148
    gPool2p60_pool60_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0157 : BasePool := (.node gPool2p60_pool60_part_0141
    gPool2p60_pool60_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0158 : BasePool := (.leaf ⟨((95,
    -5864, 52), (-3160, -95, -4940), (4940, 52, -3161)), 4, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0159 : BasePool := (.leaf ⟨((-4135, 1820,
    3740), (-4132, -2401, -3400), (476, -5032, 2975)), 1, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0160 : BasePool := (.node gPool2p60_pool60_part_0158
    gPool2p60_pool60_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0161 : BasePool := (.leaf ⟨((1865, 4400,
    -3400), (5360, -2377, -136), (-1480, -3064, -4777)), 1, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0162 : BasePool := (.leaf ⟨((5215, 2680, -140),
    (-1160, 2527, 5164), (2420, -4564, 2777)), 1, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0163 : BasePool := (.node gPool2p60_pool60_part_0161
    gPool2p60_pool60_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0164 : BasePool := (.node gPool2p60_pool60_part_0160
    gPool2p60_pool60_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0165 : BasePool := (.leaf ⟨((-5185,
    2240, 1580), (1360, -833, 5644), (2380, 5356, 217)), 1, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0166 : BasePool := (.leaf ⟨((4895, -1540,
    -2840), (2492, 5081, 1540), (2056, -2492, 4895)), 2, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0167 : BasePool := (.node gPool2p60_pool60_part_0165
    gPool2p60_pool60_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0168 : BasePool := (.leaf ⟨((3745, -4340,
    -1240), (1612, 2791, -4900), (4216, 2788, 2975)), 2, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0169 : BasePool := (.leaf ⟨((1865, 4496, -3272),
    (5360, -535, 2320), (1480, -3728, -4279)), 2, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0170 : BasePool := (.node gPool2p60_pool60_part_0168
    gPool2p60_pool60_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0171 : BasePool := (.node gPool2p60_pool60_part_0167
    gPool2p60_pool60_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0172 : BasePool := (.node gPool2p60_pool60_part_0164
    gPool2p60_pool60_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0173 : BasePool := (.leaf ⟨((1535, 4672, -3196), (-80,
    3329,
    4828), (5660, -1220, 935)), 3, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0174 : BasePool := (.leaf ⟨((-1535,
    -3460, 4480), (1820, -4697, -3004), (5360, 604, 2303)), 3, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0175 : BasePool := (.node gPool2p60_pool60_part_0173
    gPool2p60_pool60_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0176 : BasePool := (.leaf ⟨((4265,
    3976, 632), (-3640, 3415, 3080), (1720, -2632, 4951)), 3, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0177 : BasePool := (.leaf ⟨((4063, -4216,
    -340), (-1816, -1313, -5420), (3820, 3860, -2215)), 4, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0178 : BasePool := (.node gPool2p60_pool60_part_0176
    gPool2p60_pool60_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0179 : BasePool := (.node gPool2p60_pool60_part_0175
    gPool2p60_pool60_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0180 : BasePool := (.leaf ⟨((4385, 3880, 340), (-3400,
    4063,
    -2516), (-1900, 1684, 5287)), 4, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0181 : BasePool := (.leaf ⟨((-4865,
    2876, 1568), (-2140, -665, -5420), (-2480, -5068, 1601)), 4, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0182 : BasePool := (.node gPool2p60_pool60_part_0180
    gPool2p60_pool60_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0183 : BasePool := (.leaf ⟨((3895, -88, -4384), (3160,
    -4009, 2888), (-3040, -4280, -2615)), 4, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0184 : BasePool := (.leaf ⟨((-5185, 2560, 980), (-1360,
    -4223, 3836), (2380, 3164, 4327)), 3, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0185 : BasePool := (.node gPool2p60_pool60_part_0183
    gPool2p60_pool60_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0186 : BasePool := (.node gPool2p60_pool60_part_0182
    gPool2p60_pool60_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0187 : BasePool := (.node gPool2p60_pool60_part_0179
    gPool2p60_pool60_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0188 : BasePool := (.node gPool2p60_pool60_part_0172
    gPool2p60_pool60_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0189 : BasePool := (.node gPool2p60_pool60_part_0157
    gPool2p60_pool60_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0190 : BasePool := (.leaf ⟨((-4385, 2900, -2600), (-3860,
    -2713, 3484), (520, 4316,
    3937)), 3, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0191 : BasePool := (.leaf ⟨((-1985, -2860, -4720), (2420,
    4057, -3476), (4960, -3124,
    -193)), 4, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0192 : BasePool := (.node gPool2p60_pool60_part_0190
    gPool2p60_pool60_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0193 : BasePool := (.leaf ⟨((-1955, -5474, -782), (-1610,
    1357, -5474), (5290,
    -1610, -1955)), 1, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0194 : BasePool := (.leaf ⟨((-5695, 1292, -544), (940,
    1831,
    -5492), (-1040, -5420,
    -1985)), 1, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0195 : BasePool := (.node gPool2p60_pool60_part_0193
    gPool2p60_pool60_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0196 : BasePool := (.node gPool2p60_pool60_part_0192
    gPool2p60_pool60_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0197 : BasePool := (.leaf ⟨((-3145, 4760, 1360), (616,
    1975,
    -5488),
    (-4912, -2800, -1559)), 2, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0198 : BasePool := (.leaf ⟨((2615, 5000, 1600), (-1160,
    -1193, 5624),
    (5120, -2824, 457)), 2, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0199 : BasePool := (.node gPool2p60_pool60_part_0197
    gPool2p60_pool60_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0200 : BasePool := (.leaf ⟨((-5185, 2720, 340), (-2320,
    -3967, -3644),
    (-1460, -3356, 4583)), 2, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0201 : BasePool := (.leaf ⟨((2945, 1060, -4960), (-4,
    -5735,
    -1228), (-5072,
    620, -2879)), 3, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0202 : BasePool := (.node gPool2p60_pool60_part_0200
    gPool2p60_pool60_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0203 : BasePool := (.node gPool2p60_pool60_part_0199
    gPool2p60_pool60_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0204 : BasePool := (.node gPool2p60_pool60_part_0196
    gPool2p60_pool60_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0205 : BasePool := (.leaf ⟨((2335, 3260, -4280), (-3460,
    -2663, -3916), (-4120, 4084, 863)), 3, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0206 : BasePool := (.leaf ⟨((5015, 3040, 80), (2720,
    -4553,
    2504), (1360, -2104, -5303)), 3, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0207 : BasePool := (.node gPool2p60_pool60_part_0205
    gPool2p60_pool60_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0208 : BasePool := (.leaf ⟨((5695, -1360, -340), (-1088,
    -5185, 2516), (-884, -2380, -5287)), 4, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0209 : BasePool := (.leaf ⟨((-5805, 810, -210), (-774,
    -5757,
    -810), (-318, -774, 5805)), 0, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0210 : BasePool := (.node gPool2p60_pool60_part_0208
    gPool2p60_pool60_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0211 : BasePool := (.node gPool2p60_pool60_part_0207
    gPool2p60_pool60_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0212 : BasePool := (.leaf ⟨((289, 340, 5848), (-4652,
    -3545, 436), (3560, -4660, 95)), 1, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0213 : BasePool := (.leaf ⟨((2615, 2888, 4384), (4280,
    -4009,
    88), (3040, 3160, -3895)), 2, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0214 : BasePool := (.node gPool2p60_pool60_part_0212
    gPool2p60_pool60_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0215 : BasePool := (.leaf ⟨((4505, -1460, -3460), (1972,
    -3679,
    4120), (-3196, -4328, -2335)), 3, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0216 : BasePool := (.leaf ⟨((-5215, 2380, 1240), (-2228,
    -2329,
    -4900), (-1496, -4828, 2975)), 4, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0217 : BasePool := (.node gPool2p60_pool60_part_0215
    gPool2p60_pool60_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0218 : BasePool := (.node gPool2p60_pool60_part_0214
    gPool2p60_pool60_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0219 : BasePool := (.node gPool2p60_pool60_part_0211
    gPool2p60_pool60_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0220 : BasePool := (.node gPool2p60_pool60_part_0204
    gPool2p60_pool60_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0221 : BasePool := (.leaf ⟨((-289,
    -4652, -3560), (-340, -3545, 4660), (-5848, 436, -95)), 4, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0222 : BasePool := (.leaf ⟨((-2527, -1160,
    5164), (2680, -5215, 140), (4564, 2420, 2777)), 4, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0223 : BasePool := (.node gPool2p60_pool60_part_0221
    gPool2p60_pool60_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0224 : BasePool := (.leaf ⟨((1055, -4760,
    3260), (1496, -2975, -4828), (5572, 1700, 679)), 3, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0225 : BasePool := (.leaf ⟨((2879, -1228, 4960),
    (-620, -5735, -1060), (5072, -4, -2945)), 2, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0226 : BasePool := (.node gPool2p60_pool60_part_0224
    gPool2p60_pool60_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0227 : BasePool := (.node gPool2p60_pool60_part_0223
    gPool2p60_pool60_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0228 : BasePool := (.leaf ⟨((5815, -752,
    -136), (80, -439, 5848), (-760, -5800, -425)), 2, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0229 : BasePool := (.leaf ⟨((4505, 2788, 2516),
    (3460, -4609, -1088), (1460, 2320, -5185)), 3, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0230 : BasePool := (.node gPool2p60_pool60_part_0228
    gPool2p60_pool60_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0231 : BasePool := (.leaf ⟨((-2537, 3440, 4016),
    (-4720, 535, -3440), (-2384, -4720, 2537)), 4, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0232 : BasePool := (.leaf ⟨((-2585, -4340, -2980),
    (-940, 3647, -4496), (5180, -1504, -2303)), 2, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0233 : BasePool := (.node gPool2p60_pool60_part_0231
    gPool2p60_pool60_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0234 : BasePool := (.node gPool2p60_pool60_part_0230
    gPool2p60_pool60_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0235 : BasePool := (.node gPool2p60_pool60_part_0227
    gPool2p60_pool60_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0236 : BasePool := (.leaf ⟨((-479, -872, -5780), (-3880,
    4385, -340), (4372, 3796, -935)), 1, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0237 : BasePool := (.leaf ⟨((-4033, -4144, 980), (-4256,
    3967, -740), (-140, -1220, -5735)), 1, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0238 : BasePool := (.node gPool2p60_pool60_part_0236
    gPool2p60_pool60_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0239 : BasePool := (.leaf ⟨((95, 436, 5848), (-4660,
    -3545,
    340), (3560, -4652, 289)), 4, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0240 : BasePool := (.leaf ⟨((3455, 3260, -3440), (4540,
    -1055, 3560), (1360, -4760, -3145)), 2, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0241 : BasePool := (.node gPool2p60_pool60_part_0239
    gPool2p60_pool60_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0242 : BasePool := (.node gPool2p60_pool60_part_0238
    gPool2p60_pool60_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0243 : BasePool := (.leaf ⟨((-3481, -4540, 1292), (4708,
    -3455, 544), (340, 1360, 5695)), 1, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0244 : BasePool := (.leaf ⟨((1369, 5500, -1508), (1892,
    1025, 5456), (5380, -1760, -1535)), 1, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0245 : BasePool := (.node gPool2p60_pool60_part_0243
    gPool2p60_pool60_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0246 : BasePool := (.leaf ⟨((-1207, -5680, 824), (-1360,
    -535, -5680), (5576, -1360, -1207)), 1, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0247 : BasePool := (.leaf ⟨((2327, 5120, 1664), (-5120,
    2665, -1040), (-1664, -1040, 5527)), 1, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0248 : BasePool := (.node gPool2p60_pool60_part_0246
    gPool2p60_pool60_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0249 : BasePool := (.node gPool2p60_pool60_part_0245
    gPool2p60_pool60_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0250 : BasePool := (.node gPool2p60_pool60_part_0242
    gPool2p60_pool60_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0251 : BasePool := (.node gPool2p60_pool60_part_0235
    gPool2p60_pool60_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0252 : BasePool := (.node gPool2p60_pool60_part_0220
    gPool2p60_pool60_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0253 : BasePool := (.node gPool2p60_pool60_part_0189
    gPool2p60_pool60_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0254 : BasePool := (.node gPool2p60_pool60_part_0126
    gPool2p60_pool60_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0255 : BasePool := (.leaf ⟨((1865, 80, -5560), (2032,
    5449,
    760), (5176, -2168, 1705)), 1, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0256 : BasePool := (.leaf ⟨((2273, -964, -5320), (-2564,
    -5273, -140),
    (-4760, 2380, -2465)), 1, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0257 : BasePool := (.node gPool2p60_pool60_part_0255
    gPool2p60_pool60_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0258 : BasePool := (.leaf ⟨((-3521, 2128, 4180), (-3040,
    2945,
    -4060), (-3572, -4604, -665)), 1, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0259 : BasePool := (.leaf ⟨((3239, -1348, -4700), (3140,
    4895, 760),
    (3748, -2936, 3425)), 2, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0260 : BasePool := (.node gPool2p60_pool60_part_0258
    gPool2p60_pool60_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0261 : BasePool := (.node gPool2p60_pool60_part_0257
    gPool2p60_pool60_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0262 : BasePool := (.leaf ⟨((1943, 5360, -1376), (-2320,
    -535, -5360), (-5024, 2320, 1943)), 2, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0263 : BasePool := (.leaf ⟨((-1129, -5728, -560), (-5600,
    1225,
    -1240), (1328, 296, -5705)), 2, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0264 : BasePool := (.node gPool2p60_pool60_part_0262
    gPool2p60_pool60_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0265 : BasePool := (.leaf ⟨((1879, 2728, -4840), (-4840,
    -1705, -2840), (-2728, 4904, 1705)), 2, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0266 : BasePool := (.leaf ⟨((-1369, 1892, 5380), (-5500,
    1025, -1760), (-1508, -5456, 1535)), 2, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0267 : BasePool := (.node gPool2p60_pool60_part_0265
    gPool2p60_pool60_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0268 : BasePool := (.node gPool2p60_pool60_part_0264
    gPool2p60_pool60_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0269 : BasePool := (.node gPool2p60_pool60_part_0261
    gPool2p60_pool60_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0270 : BasePool := (.leaf ⟨((-5015,
    -80, -3040), (-2992, -919, 4960), (-544, 5792, 745)), 2, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0271 : BasePool := (.leaf ⟨((-3785, 4120,
    1760), (-3560, -1367, -4456), (-2720, -3944, 3383)), 2, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0272 : BasePool := (.node gPool2p60_pool60_part_0270
    gPool2p60_pool60_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0273 : BasePool := (.leaf ⟨((5537,
    -1484, -1240), (-884, -5287, 2380), (-1720, -2060, -5215)), 3, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0274 : BasePool := (.leaf ⟨((-2615,
    -1720, 4960), (4792, 1481, 3040), (-2144, 5408, 745)), 3, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0275 : BasePool := (.node gPool2p60_pool60_part_0273
    gPool2p60_pool60_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0276 : BasePool := (.node gPool2p60_pool60_part_0272
    gPool2p60_pool60_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0277 : BasePool := (.leaf ⟨((-1591, 712, 5600), (5320,
    2135,
    1240), (-1888, 5416, -1225)), 3, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0278 : BasePool := (.leaf ⟨((-4415, 2720, 2740), (-80,
    4097,
    -4196), (-3860, -3196, -3047)), 3, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0279 : BasePool := (.node gPool2p60_pool60_part_0277
    gPool2p60_pool60_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0280 : BasePool := (.leaf ⟨((5863, 116, -100), (-116,
    863,
    -5800), (-100, 5800, 865)), 4, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0281 : BasePool := (.leaf ⟨((5665, 980, 1160), (-1388,
    5159,
    2420), (-616, -2612, 5215)), 4, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0282 : BasePool := (.node gPool2p60_pool60_part_0280
    gPool2p60_pool60_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0283 : BasePool := (.node gPool2p60_pool60_part_0279
    gPool2p60_pool60_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0284 : BasePool := (.node gPool2p60_pool60_part_0276
    gPool2p60_pool60_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0285 : BasePool := (.node gPool2p60_pool60_part_0269
    gPool2p60_pool60_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0286 : BasePool := (.leaf ⟨((5719, -1192, -520), (1240,
    5705, 560), (392, -656, 5815)), 4,
    4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0287 : BasePool := (.leaf ⟨((1369, 1508, -5500), (5380,
    1535, 1760), (1892, -5456, -1025)), 4, 4, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0288 : BasePool := (.node gPool2p60_pool60_part_0286
    gPool2p60_pool60_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0289 : BasePool := (.leaf ⟨((-4505, -3532, -1276), (-340,
    -1601, 5632), (-3740, 4400, 1025)), 4, 5,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0290 : BasePool := (.leaf ⟨((1825, 4664, -3052), (4760,
    -2975, -1700), (-2900, -1948, -4711)), 4, 6, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0291 : BasePool := (.node gPool2p60_pool60_part_0289
    gPool2p60_pool60_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0292 : BasePool := (.node gPool2p60_pool60_part_0288
    gPool2p60_pool60_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0293 : BasePool := (.leaf ⟨((5695, -1040, 940), (1088,
    5759,
    -220), (-884, 388, 5785)), 1, 1,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0294 : BasePool := (.leaf ⟨((-4769, 3160, -1292), (1592,
    95,
    -5644), (-3020, -4940, -935)), 1, 2, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0295 : BasePool := (.node gPool2p60_pool60_part_0293
    gPool2p60_pool60_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0296 : BasePool := (.leaf ⟨((2879, 620, 5072), (-1228,
    5735,
    -4), (-4960, -1060, 2945)), 1, 2, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0297 : BasePool := (.leaf ⟨((3383, 2720, -3944), (-2720,
    5065, 1160), (3944, 1160, 4183)), 2, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0298 : BasePool := (.node gPool2p60_pool60_part_0296
    gPool2p60_pool60_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0299 : BasePool := (.node gPool2p60_pool60_part_0295
    gPool2p60_pool60_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0300 : BasePool := (.node gPool2p60_pool60_part_0292
    gPool2p60_pool60_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0301 : BasePool := (.leaf ⟨((4505, 2516, 2788), (2060,
    1985,
    -5120), (-3140, 4912, 641)), 2,
    5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0302 : BasePool := (.leaf ⟨((5281, -808, 2420), (2200,
    -1375, -5260), (1292, 5644, -935)), 4, 4, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0303 : BasePool := (.node gPool2p60_pool60_part_0301
    gPool2p60_pool60_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0304 : BasePool := (.leaf ⟨((1055, 5560, 1540), (392,
    -1631,
    5620), (5756, -908, -665)), 4, 4, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0305 : BasePool := (.leaf ⟨((1865, 4400, -3400), (-4400,
    -1025, -3740), (-3400, 3740, 2975)), 1, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0306 : BasePool := (.node gPool2p60_pool60_part_0304
    gPool2p60_pool60_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0307 : BasePool := (.node gPool2p60_pool60_part_0303
    gPool2p60_pool60_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0308 : BasePool := (.leaf ⟨((-599, 5560, 1768), (632,
    -1705,
    5576), (5800, 760, -425)), 1, 2, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0309 : BasePool := (.leaf ⟨((2713, -4316, -2900), (-3484,
    -3937, 2600), (-3860, 520, -4385)), 1, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0310 : BasePool := (.node gPool2p60_pool60_part_0308
    gPool2p60_pool60_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0311 : BasePool := (.leaf ⟨((5185, 2320, 1460), (1088,
    -4609, 3460), (2516, -2788, -4505)), 2, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0312 : BasePool := (.leaf ⟨((-5185, -2560, -980), (1360,
    -4223, 3836), (-2380, 3164, 4327)), 2, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0313 : BasePool := (.node gPool2p60_pool60_part_0311
    gPool2p60_pool60_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0314 : BasePool := (.node gPool2p60_pool60_part_0310
    gPool2p60_pool60_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0315 : BasePool := (.node gPool2p60_pool60_part_0307
    gPool2p60_pool60_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0316 : BasePool := (.node gPool2p60_pool60_part_0300
    gPool2p60_pool60_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0317 : BasePool := (.node gPool2p60_pool60_part_0285
    gPool2p60_pool60_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0318 : BasePool := (.leaf ⟨((-1921, 4672, -2980), (1360,
    3455, 4540), (5372,
    796, -2215)), 3, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0319 : BasePool := (.leaf ⟨((4513, 3020, -2216), (-3700,
    4135, -1900), (584, 2860,
    5087)), 3, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0320 : BasePool := (.node gPool2p60_pool60_part_0318
    gPool2p60_pool60_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0321 : BasePool := (.leaf ⟨((-3383, 1760, 4456), (2720,
    -3785, 3560), (3944, 4120,
    1367)), 3, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0322 : BasePool := (.leaf ⟨((-4583, 3644, -340), (3356,
    3967, -2720), (-1460, -2320,
    -5185)), 4, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0323 : BasePool := (.node gPool2p60_pool60_part_0321
    gPool2p60_pool60_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0324 : BasePool := (.node gPool2p60_pool60_part_0320
    gPool2p60_pool60_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0325 : BasePool := (.leaf ⟨((1865, -4400, 3400), (4400,
    -1025, -3740),
    (3400, 3740, 2975)), 4, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0326 : BasePool := (.leaf ⟨((-4097, -4196, 80), (-3196,
    3047, -3860), (2720,
    -2740, -4415)), 2, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0327 : BasePool := (.node gPool2p60_pool60_part_0325
    gPool2p60_pool60_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0328 : BasePool := (.leaf ⟨((4769, 308, -3400), (2420,
    3815,
    3740), (2408,
    -4444, 2975)), 1, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0329 : BasePool := (.leaf ⟨((-4947, -3150, 54), (-2754,
    4275, -2922), (1530, -2490,
    -5085)), 0, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0330 : BasePool := (.node gPool2p60_pool60_part_0328
    gPool2p60_pool60_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0331 : BasePool := (.node gPool2p60_pool60_part_0327
    gPool2p60_pool60_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0332 : BasePool := (.node gPool2p60_pool60_part_0324
    gPool2p60_pool60_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0333 : BasePool := (.leaf ⟨((-641, 3140, 4912), (-2788,
    -4505,
    2516), (5120, -2060, 1985)), 3, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0334 : BasePool := (.leaf ⟨((-4001, -3700, -2168), (268,
    -3175,
    4924), (-4280, 3260, 2335)), 3, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0335 : BasePool := (.node gPool2p60_pool60_part_0333
    gPool2p60_pool60_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0336 : BasePool := (.leaf ⟨((-2023, -4964, -2380),
    (-1700,
    2975, -4760), (5236, -952, -2465)), 3, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0337 : BasePool := (.leaf ⟨((-3145, -3944, -2992),
    (-4760,
    3383, 544), (1360, 2720, -5015)), 3, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0338 : BasePool := (.node gPool2p60_pool60_part_0336
    gPool2p60_pool60_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0339 : BasePool := (.node gPool2p60_pool60_part_0335
    gPool2p60_pool60_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0340 : BasePool := (.leaf ⟨((961, 3440, -4652),
    (-4448, 3455, 1636), (3700, 3260, 3175)), 3, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0341 : BasePool := (.leaf ⟨((-2335, -4924, 2168), (-3260,
    3175, 3700), (-4280, 268, -4001)), 1, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0342 : BasePool := (.node gPool2p60_pool60_part_0340
    gPool2p60_pool60_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0343 : BasePool := (.leaf ⟨((-4097, 80, -4196), (-2720,
    4415, 2740), (3196, 3860, -3047)), 3, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0344 : BasePool := (.leaf ⟨((-2585, -3580, 3860), (4988,
    -3041,
    520), (1684, 3512, 4385)), 4, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0345 : BasePool := (.node gPool2p60_pool60_part_0343
    gPool2p60_pool60_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0346 : BasePool := (.node gPool2p60_pool60_part_0342
    gPool2p60_pool60_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0347 : BasePool := (.node gPool2p60_pool60_part_0339
    gPool2p60_pool60_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0348 : BasePool := (.node gPool2p60_pool60_part_0332
    gPool2p60_pool60_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0349 : BasePool := (.leaf ⟨((-5705, 40,
    1360), (-40, 5855, -340), (-1360, -340, -5695)), 1, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0350 : BasePool := (.leaf ⟨((-577, -5836, 80),
    (-5164, 473, -2740), (2720, -340, -5185)), 1, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0351 : BasePool := (.node gPool2p60_pool60_part_0349
    gPool2p60_pool60_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0352 : BasePool := (.leaf ⟨((-4865, 2416,
    -2212), (-3040, -1855, 4660), (1220, 5012, 2791)), 2, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0353 : BasePool := (.leaf ⟨((-535, 5840, -80),
    (80, -73, -5864), (-5840, -536, -73)), 2, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0354 : BasePool := (.node gPool2p60_pool60_part_0352
    gPool2p60_pool60_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0355 : BasePool := (.node gPool2p60_pool60_part_0351
    gPool2p60_pool60_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0356 : BasePool := (.leaf ⟨((-4415, -532,
    -3824), (-2380, -4199, 3332), (-3040, 4060, 2945)), 3, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0357 : BasePool := (.leaf ⟨((-5527, -1664,
    -1040), (1664, -2327, -5120), (1040, -5120, 2665)), 4, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0358 : BasePool := (.node gPool2p60_pool60_part_0356
    gPool2p60_pool60_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0359 : BasePool := (.leaf ⟨((4897,
    2860, -1496), (-2860, 2585, -4420), (-1496, 4420, 3553)), 1, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0360 : BasePool := (.leaf ⟨((-4865, 1360,
    2980), (224, -5185, 2732), (3268, 2380, 4249)), 1, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0361 : BasePool := (.node gPool2p60_pool60_part_0359
    gPool2p60_pool60_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0362 : BasePool := (.node gPool2p60_pool60_part_0358
    gPool2p60_pool60_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0363 : BasePool := (.node gPool2p60_pool60_part_0355
    gPool2p60_pool60_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0364 : BasePool := (.leaf ⟨((-4903, 1580, 2804), (2900,
    4385, 2600), (-1396, 3560, -4447)), 1, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0365 : BasePool := (.leaf ⟨((-3367, 4580, -1444), (1820,
    -415, -5560), (-4444, -3640, -1183)), 1, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0366 : BasePool := (.node gPool2p60_pool60_part_0364
    gPool2p60_pool60_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0367 : BasePool := (.leaf ⟨((-5857, -280, -124), (280,
    -3935, -4340), (124, -4340, 3943)), 1, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0368 : BasePool := (.leaf ⟨((-4825, -2740, -1900),
    (-1396,
    -1375, 5528), (-3028, 5000, 479)), 1, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0369 : BasePool := (.node gPool2p60_pool60_part_0367
    gPool2p60_pool60_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0370 : BasePool := (.node gPool2p60_pool60_part_0366
    gPool2p60_pool60_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0371 : BasePool := (.leaf ⟨((-65, 2380, -5360), (-5420,
    2023, 964), (2240, 4964, 2177)), 1, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0372 : BasePool := (.leaf ⟨((1855, -5228, -1904), (4940,
    2471, -1972), (2560, -980, 5185)), 1, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0373 : BasePool := (.node gPool2p60_pool60_part_0371
    gPool2p60_pool60_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0374 : BasePool := (.leaf ⟨((-4825, 3164, 1052), (-3260,
    -4865, -320), (700, -848, 5761)), 1, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0375 : BasePool := (.leaf ⟨((5735, -1228, -4), (620,
    2879,
    5072), (-1060, -4960, 2945)), 1, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0376 : BasePool := (.node gPool2p60_pool60_part_0374
    gPool2p60_pool60_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0377 : BasePool := (.node gPool2p60_pool60_part_0373
    gPool2p60_pool60_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0378 : BasePool := (.node gPool2p60_pool60_part_0370
    gPool2p60_pool60_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0379 : BasePool := (.node gPool2p60_pool60_part_0363
    gPool2p60_pool60_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0380 : BasePool := (.node gPool2p60_pool60_part_0348
    gPool2p60_pool60_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0381 : BasePool := (.node gPool2p60_pool60_part_0317
    gPool2p60_pool60_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0382 : BasePool := (.leaf ⟨((3785, -4480, -40), (-2240,
    -1847, -5096), (3880,
    3304, -2903)), 1, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0383 : BasePool := (.leaf ⟨((-4865, 2416, 2212), (-3040,
    -1855, -4660), (-1220,
    -5012, 2791)), 1, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0384 : BasePool := (.node gPool2p60_pool60_part_0382
    gPool2p60_pool60_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0385 : BasePool := (.leaf ⟨((1879, -4840, 2728), (-2728,
    1705, 4904), (-4840,
    -2840, -1705)), 3, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0386 : BasePool := (.leaf ⟨((-3545, -3460, -3140), (2524,
    -4735, 2368), (-3932, 80,
    4351)), 3, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0387 : BasePool := (.node gPool2p60_pool60_part_0385
    gPool2p60_pool60_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0388 : BasePool := (.node gPool2p60_pool60_part_0384
    gPool2p60_pool60_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0389 : BasePool := (.leaf ⟨((3073, -4720, 1636), (3200,
    385,
    -4900),
    (3836, 3460, 2777)), 3, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0390 : BasePool := (.leaf ⟨((4825, 3260, 700), (3164,
    -4865,
    848), (1052,
    -320, -5761)), 3, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0391 : BasePool := (.node gPool2p60_pool60_part_0389
    gPool2p60_pool60_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0392 : BasePool := (.leaf ⟨((-5185, 340, 2720), (-1460,
    4583, -3356),
    (-2320, -3644, -3967)), 3, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0393 : BasePool := (.leaf ⟨((3295, -3244, 3608), (340,
    4505,
    3740), (-4840,
    -1892, 2719)), 4, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0394 : BasePool := (.node gPool2p60_pool60_part_0392
    gPool2p60_pool60_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0395 : BasePool := (.node gPool2p60_pool60_part_0391
    gPool2p60_pool60_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0396 : BasePool := (.node gPool2p60_pool60_part_0388
    gPool2p60_pool60_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0397 : BasePool := (.leaf ⟨((-935, -2140, -5380), (3740,
    3937, -2216), (4420, -3784, 737)), 4, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0398 : BasePool := (.leaf ⟨((2637, -5166, 870), (-4770,
    -1965,
    2790), (-2166, -1962, -5085)), 0, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0399 : BasePool := (.node gPool2p60_pool60_part_0397
    gPool2p60_pool60_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0400 : BasePool := (.leaf ⟨((3213, -4734, -1290), (-4590,
    -2355, -2790), (1734, 2538, -4995)), 0, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0401 : BasePool := (.leaf ⟨((4513, -2216, 3020), (-584,
    -5087,
    -2860), (3700, 1900, -4135)), 2, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0402 : BasePool := (.node gPool2p60_pool60_part_0400
    gPool2p60_pool60_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0403 : BasePool := (.node gPool2p60_pool60_part_0399
    gPool2p60_pool60_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0404 : BasePool := (.leaf ⟨((3871, 2728, -3460),
    (1240, 3745, 4340), (4228, -3596, 1895)), 2, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0405 : BasePool := (.leaf ⟨((-5761, 1052, -320), (700,
    4825, 3260), (848, 3164, -4865)), 2, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0406 : BasePool := (.node gPool2p60_pool60_part_0404
    gPool2p60_pool60_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0407 : BasePool := (.leaf ⟨((-5633, 1540, -544), (-740,
    -665, 5780), (1456, 5620, 833)), 2, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0408 : BasePool := (.leaf ⟨((3415, -4760, -280), (4760,
    3383,
    544), (-280, -544, 5833)), 2, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0409 : BasePool := (.node gPool2p60_pool60_part_0407
    gPool2p60_pool60_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0410 : BasePool := (.node gPool2p60_pool60_part_0406
    gPool2p60_pool60_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0411 : BasePool := (.node gPool2p60_pool60_part_0403
    gPool2p60_pool60_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0412 : BasePool := (.node gPool2p60_pool60_part_0396
    gPool2p60_pool60_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0413 : BasePool := (.leaf ⟨((3295,
    -3608, -3244), (4840, 2719, 1892), (340, -3740, 4505)), 2, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0414 : BasePool := (.leaf ⟨((1375, 808,
    -5644), (-2200, -5281, -1292), (-5260, 2420, -935)), 2, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0415 : BasePool := (.node gPool2p60_pool60_part_0413
    gPool2p60_pool60_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0416 : BasePool := (.leaf ⟨((1375,
    -5528, -1396), (5000, 479, 3028), (-2740, -1900, 4825)), 2, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0417 : BasePool := (.leaf ⟨((-4639, -452,
    3560), (3580, -985, 4540), (248, 5764, 1055)), 3, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0418 : BasePool := (.node gPool2p60_pool60_part_0416
    gPool2p60_pool60_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0419 : BasePool := (.node gPool2p60_pool60_part_0415
    gPool2p60_pool60_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0420 : BasePool := (.leaf ⟨((-4993,
    3076, 80), (2524, 4007, 3460), (1760, 2980, -4735)), 3, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0421 : BasePool := (.leaf ⟨((4415, 3820, 560),
    (2252, -3239, 4340), (3136, -3052, -3905)), 3, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0422 : BasePool := (.node gPool2p60_pool60_part_0420
    gPool2p60_pool60_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0423 : BasePool := (.leaf ⟨((-3689, 4352,
    1360), (4480, 3785, 40), (-848, 1064, -5705)), 3, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0424 : BasePool := (.leaf ⟨((-5273, 2564, -140),
    (964, 2273, 5320), (2380, 4760, -2465)), 3, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0425 : BasePool := (.node gPool2p60_pool60_part_0423
    gPool2p60_pool60_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0426 : BasePool := (.node gPool2p60_pool60_part_0422
    gPool2p60_pool60_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0427 : BasePool := (.node gPool2p60_pool60_part_0419
    gPool2p60_pool60_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0428 : BasePool := (.leaf ⟨((4735,
    1760, 2980), (80, 4993, -3076), (-3460, 2524, 4007)), 3, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0429 : BasePool := (.leaf ⟨((-5185, -1580,
    2240), (-2380, 217, -5356), (1360, -5644, -833)), 3, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0430 : BasePool := (.node gPool2p60_pool60_part_0428
    gPool2p60_pool60_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0431 : BasePool := (.leaf ⟨((2329,
    -4828, -2380), (-4900, -2975, 1240), (-2228, 1496, -5215)), 4, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0432 : BasePool := (.leaf ⟨((-3545,
    -3460, 3140), (-3068, -1249, -4840), (3524, -4568, -1055)), 4, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0433 : BasePool := (.node gPool2p60_pool60_part_0431
    gPool2p60_pool60_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0434 : BasePool := (.node gPool2p60_pool60_part_0430
    gPool2p60_pool60_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0435 : BasePool := (.leaf ⟨((-3521, 3572, -3040), (4180,
    665, -4060), (-2128, -4604, -2945)), 4, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0436 : BasePool := (.leaf ⟨((5215, 2420, 1160), (2612,
    -5159, -980), (616, 1388, -5665)), 4, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0437 : BasePool := (.node gPool2p60_pool60_part_0435
    gPool2p60_pool60_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0438 : BasePool := (.leaf ⟨((-5665, 340, 1480), (-1516,
    -935, -5588), (-88, -5780, 991)), 4, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0439 : BasePool := (.leaf ⟨((-4903, -1580, -2804),
    (-2900,
    4385, 2600), (1396, 3560, -4447)), 4, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0440 : BasePool := (.node gPool2p60_pool60_part_0438
    gPool2p60_pool60_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0441 : BasePool := (.node gPool2p60_pool60_part_0437
    gPool2p60_pool60_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0442 : BasePool := (.node gPool2p60_pool60_part_0434
    gPool2p60_pool60_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0443 : BasePool := (.node gPool2p60_pool60_part_0427
    gPool2p60_pool60_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0444 : BasePool := (.node gPool2p60_pool60_part_0412
    gPool2p60_pool60_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0445 : BasePool := (.leaf ⟨((-4631, -2992, 2000), (2480,
    -5015, -1760), (2608, -544,
    5225)), 4, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0446 : BasePool := (.leaf ⟨((-3895, 3160, 3040), (-88,
    4009,
    -4280), (-4384, -2888,
    -2615)), 4, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0447 : BasePool := (.node gPool2p60_pool60_part_0445
    gPool2p60_pool60_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0448 : BasePool := (.leaf ⟨((4895, 1540, -2840), (-2492,
    5081, -1540), (2056,
    2492, 4895)), 4, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0449 : BasePool := (.leaf ⟨((5735, 1228, 4), (-620, 2879,
    5072), (1060, -4960,
    2945)), 4, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0450 : BasePool := (.node gPool2p60_pool60_part_0448
    gPool2p60_pool60_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0451 : BasePool := (.node gPool2p60_pool60_part_0447
    gPool2p60_pool60_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0452 : BasePool := (.leaf ⟨((3871, 4228, 1240), (3460,
    -1895, -4340),
    (-2728, 3596, -3745)), 1, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0453 : BasePool := (.leaf ⟨((5215, -1160, -2420), (-616,
    -5665, 1388),
    (-2612, -980, -5159)), 1, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0454 : BasePool := (.node gPool2p60_pool60_part_0452
    gPool2p60_pool60_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0455 : BasePool := (.leaf ⟨((-3905, -4340, -560), (-2156,
    1255,
    5308), (-3808, 3740, -2431)), 1, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0456 : BasePool := (.leaf ⟨((1879, 2728, 4840), (-4840,
    -1705,
    2840), (2728, -4904, 1705)), 1, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0457 : BasePool := (.node gPool2p60_pool60_part_0455
    gPool2p60_pool60_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0458 : BasePool := (.node gPool2p60_pool60_part_0454
    gPool2p60_pool60_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0459 : BasePool := (.node gPool2p60_pool60_part_0451
    gPool2p60_pool60_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0460 : BasePool := (.leaf ⟨((-5065, 2720,
    1160), (-2720, -3383, -3944), (-1160, -3944, 4183)), 1, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0461 : BasePool := (.leaf ⟨((3745, -3596,
    2728), (-4340, -1895, 3460), (-1240, -4228, -3871)), 1, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0462 : BasePool := (.node gPool2p60_pool60_part_0460
    gPool2p60_pool60_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0463 : BasePool := (.leaf ⟨((4169,
    -208, 4120), (2000, 5225, -1760), (-3608, 2656, 3785)), 2, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0464 : BasePool := (.leaf ⟨((5185, 1360,
    -2380), (2144, -5185, 1708), (-1708, -2380, -5081)), 2, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0465 : BasePool := (.node gPool2p60_pool60_part_0463
    gPool2p60_pool60_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0466 : BasePool := (.node gPool2p60_pool60_part_0462
    gPool2p60_pool60_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0467 : BasePool := (.leaf ⟨((5087, -1480, -2516), (1480,
    5665, -340), (2516, -340, 5287)), 2, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0468 : BasePool := (.leaf ⟨((5735,
    -4, 1228), (1060, -2945, -4960), (620, 5072, -2879)), 2, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0469 : BasePool := (.node gPool2p60_pool60_part_0467
    gPool2p60_pool60_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0470 : BasePool := (.leaf ⟨((2945,
    3824, -3332), (-3040, 4415, 2380), (4060, 532, 4199)), 2, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0471 : BasePool := (.leaf ⟨((1975, 2128,
    5096), (2800, 4279, -2872), (-4760, 3400, 425)), 2, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0472 : BasePool := (.node gPool2p60_pool60_part_0470
    gPool2p60_pool60_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0473 : BasePool := (.node gPool2p60_pool60_part_0469
    gPool2p60_pool60_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0474 : BasePool := (.node gPool2p60_pool60_part_0466
    gPool2p60_pool60_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0475 : BasePool := (.node gPool2p60_pool60_part_0459
    gPool2p60_pool60_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0476 : BasePool := (.leaf ⟨((1975, 4760, 2800), (5096,
    -425,
    -2872), (-2128, 3400, -4279)), 3, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0477 : BasePool := (.leaf ⟨((479, -5000, -3028), (5528,
    1375, -1396), (1900, -2740, 4825)), 3, 2, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0478 : BasePool := (.node gPool2p60_pool60_part_0476
    gPool2p60_pool60_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0479 : BasePool := (.leaf ⟨((4903, -2140, 2404), (380,
    4735,
    3440), (-3196, -2720, 4097)), 3, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0480 : BasePool := (.leaf ⟨((-4447, -3560, -1396), (2600,
    -4385, 2900), (-2804, 1580, 4903)), 3, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0481 : BasePool := (.node gPool2p60_pool60_part_0479
    gPool2p60_pool60_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0482 : BasePool := (.node gPool2p60_pool60_part_0478
    gPool2p60_pool60_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0483 : BasePool := (.leaf ⟨((4289, -620, -3952), (52,
    -5785,
    964), (-4000, -740, -4225)), 3, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0484 : BasePool := (.leaf ⟨((-311, 2600, 5248), (5848,
    425,
    136), (-320, 5240, -2615)), 3, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0485 : BasePool := (.node gPool2p60_pool60_part_0483
    gPool2p60_pool60_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0486 : BasePool := (.leaf ⟨((2975, -740, 5000), (-4964,
    665,
    3052), (-952, -5780, -289)), 3, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0487 : BasePool := (.leaf ⟨((-2729, 2072, -4760), (4760,
    3145, -1360), (2072, -4496, -3145)), 3, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0488 : BasePool := (.node gPool2p60_pool60_part_0486
    gPool2p60_pool60_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0489 : BasePool := (.node gPool2p60_pool60_part_0485
    gPool2p60_pool60_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0490 : BasePool := (.node gPool2p60_pool60_part_0482
    gPool2p60_pool60_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0491 : BasePool := (.leaf ⟨((1631, 3592, 4340), (-3400,
    -2975, 3740), (4492, -3556, 1255)), 3, 4,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0492 : BasePool := (.leaf ⟨((2201, 5332, -1060), (2420,
    -1985, -4960), (-4868, 1424, -2945)), 3, 4, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0493 : BasePool := (.node gPool2p60_pool60_part_0491
    gPool2p60_pool60_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0494 : BasePool := (.leaf ⟨((4097, 2404, 3440), (-3196,
    4903, 380), (-2720, -2140, 4735)), 3, 4, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0495 : BasePool := (.leaf ⟨((5735, 340, -1180), (-620,
    -4063, -4184), (-1060, 4216, -3937)), 3, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0496 : BasePool := (.node gPool2p60_pool60_part_0494
    gPool2p60_pool60_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0497 : BasePool := (.node gPool2p60_pool60_part_0493
    gPool2p60_pool60_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0498 : BasePool := (.leaf ⟨((4385, 520, 3860), (2600,
    3937,
    -3484), (-2900, 4316, 2713)), 3, 5, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0499 : BasePool := (.leaf ⟨((5537, 1240, -1484), (1720,
    -5215, 2060), (-884, -2380, -5287)), 4, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0500 : BasePool := (.node gPool2p60_pool60_part_0498
    gPool2p60_pool60_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0501 : BasePool := (.leaf ⟨((-1313, -40, -5716), (-5240,
    -2335, 1220), (-2284, 5380, 487)), 4, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0502 : BasePool := (.leaf ⟨((3097, 4604, -1900), (3196,
    -3553, -3400), (-3820, 760, -4385)), 4, 4, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0503 : BasePool := (.node gPool2p60_pool60_part_0501
    gPool2p60_pool60_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0504 : BasePool := (.node gPool2p60_pool60_part_0500
    gPool2p60_pool60_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0505 : BasePool := (.node gPool2p60_pool60_part_0497
    gPool2p60_pool60_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0506 : BasePool := (.node gPool2p60_pool60_part_0490
    gPool2p60_pool60_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0507 : BasePool := (.node gPool2p60_pool60_part_0475
    gPool2p60_pool60_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0508 : BasePool := (.node gPool2p60_pool60_part_0444
    gPool2p60_pool60_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0509 : BasePool := (.node gPool2p60_pool60_part_0381
    gPool2p60_pool60_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p60_pool60_part_0510 : BasePool := (.node gPool2p60_pool60_part_0254
    gPool2p60_pool60_part_0509)

/-- Generated certificate root. -/
noncomputable def pool60 : BasePool := gPool2p60_pool60_part_0510

theorem pool60_ok : poolValid 17 23 dirs17 dirs23 pool60 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
