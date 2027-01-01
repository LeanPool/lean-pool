/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p23 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool23` for the quad geo pool2p23 case. -/
noncomputable abbrev gPool2p23_pool23_part_0000 : BasePool := (.leaf ⟨((665, 5420, 2140), (-4180,
    -1057, 3976), (4060, -1976, 3743)), 2, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0001 : BasePool := (.leaf ⟨((833, 5644, -1360), (-5356,
    217,
    -2380), (-2240, 1580, 5185)), 3, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0002 : BasePool := (.node gPool2p23_pool23_part_0000
    gPool2p23_pool23_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0003 : BasePool := (.leaf ⟨((4505, 340, 3740), (-3532,
    -1601,
    4400), (1276, -5632, -1025)), 3, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0004 : BasePool := (.leaf ⟨((703, 5504, 1900), (4496,
    703,
    -3700),
    (-3700, 1900, -4135)), 3, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0005 : BasePool := (.node gPool2p23_pool23_part_0003
    gPool2p23_pool23_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0006 : BasePool := (.node gPool2p23_pool23_part_0002
    gPool2p23_pool23_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0007 : BasePool := (.leaf ⟨((5065, -1480, 2560), (2872,
    3671,
    -3560), (-704, 4328, 3895)), 3, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0008 : BasePool := (.leaf ⟨((-3937, 3784, -2140), (2216,
    -737, -5380),
    (-3740, -4420, -935)), 3, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0009 : BasePool := (.node gPool2p23_pool23_part_0007
    gPool2p23_pool23_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0010 : BasePool := (.leaf ⟨((-311, -5248, -2600), (320,
    -2615,
    5240), (-5848, 136, 425)), 3, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0011 : BasePool := (.leaf ⟨((2327, -1664, 5120), (1664,
    5527, 1040),
    (-5120, 1040, 2665)), 3, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0012 : BasePool := (.node gPool2p23_pool23_part_0010
    gPool2p23_pool23_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0013 : BasePool := (.node gPool2p23_pool23_part_0009
    gPool2p23_pool23_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0014 : BasePool := (.node gPool2p23_pool23_part_0006
    gPool2p23_pool23_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0015 : BasePool := (.leaf ⟨((95, -4940, -3160), (-52,
    -3161, 4940), (-5864, -52, -95)), 3, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0016 : BasePool := (.leaf ⟨((1225, 5600, 1240), (-1888,
    1591,
    -5320), (-5416, 712, 2135)), 3, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0017 : BasePool := (.node gPool2p23_pool23_part_0015
    gPool2p23_pool23_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0018 : BasePool := (.leaf ⟨((1559, 4912, -2800), (1360,
    -3145,
    -4760), (-5488, 616, -1975)), 3, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0019 : BasePool := (.leaf ⟨((-3145, -3560, 3440), (1768,
    2999, 4720),
    (-4624, 3568, -535)), 3, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0020 : BasePool := (.node gPool2p23_pool23_part_0018
    gPool2p23_pool23_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0021 : BasePool := (.node gPool2p23_pool23_part_0017
    gPool2p23_pool23_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0022 : BasePool := (.leaf ⟨((535, -1360, 5680), (2896,
    5015,
    928), (-5072, 2720, 1129)), 3, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0023 : BasePool := (.leaf ⟨((-2377, -5360, -136), (-4400,
    1865, 3400),
    (-3064, 1480, -4777)), 3, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0024 : BasePool := (.node gPool2p23_pool23_part_0022
    gPool2p23_pool23_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0025 : BasePool := (.leaf ⟨((-1537, -5660, -16), (-3580,
    985,
    -4540), (4384, -1180, -3713)), 3, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0026 : BasePool := (.leaf ⟨((4967, -1460, 2756), (-2860,
    -65, 5120),
    (-1244, -5680, -767)), 3, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0027 : BasePool := (.node gPool2p23_pool23_part_0025
    gPool2p23_pool23_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0028 : BasePool := (.node gPool2p23_pool23_part_0024
    gPool2p23_pool23_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0029 : BasePool := (.node gPool2p23_pool23_part_0021
    gPool2p23_pool23_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0030 : BasePool := (.node gPool2p23_pool23_part_0014
    gPool2p23_pool23_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0031 : BasePool := (.leaf ⟨((3169, -1180,
    4792), (-4708, 985, 3356), (-1480, -5660, -415)), 3, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0032 : BasePool := (.leaf ⟨((-3161, 4580, 1852),
    (1948, -865, 5464), (4540, 3560, -1055)), 3, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0033 : BasePool := (.node gPool2p23_pool23_part_0031
    gPool2p23_pool23_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0034 : BasePool := (.leaf ⟨((-4417, 3820, -544),
    (-140, -985, -5780), (-3856, -4340, 833)), 3, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0035 : BasePool := (.leaf ⟨((-665, 740, -5780), (-4964,
    2975, 952), (3052, 5000, 289)), 3, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0036 : BasePool := (.node gPool2p23_pool23_part_0034
    gPool2p23_pool23_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0037 : BasePool := (.node gPool2p23_pool23_part_0033
    gPool2p23_pool23_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0038 : BasePool := (.leaf ⟨((-4169, 2840, 2992),
    (-3992, -1705, -3944), (-1040, -4840, 3145)), 3, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0039 : BasePool := (.leaf ⟨((-2585, 4340, 2980),
    (5236, 2465, 952), (-548, 3080, -4961)), 3, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0040 : BasePool := (.node gPool2p23_pool23_part_0038
    gPool2p23_pool23_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0041 : BasePool := (.leaf ⟨((-4057, 2860, -3124),
    (-2420, 1985, 4960), (3476, 4720, -193)), 3, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0042 : BasePool := (.leaf ⟨((-2777, -4900, 1636), (3460,
    -385, 4720), (-3836, 3200, 3073)), 3, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0043 : BasePool := (.node gPool2p23_pool23_part_0041
    gPool2p23_pool23_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0044 : BasePool := (.node gPool2p23_pool23_part_0040
    gPool2p23_pool23_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0045 : BasePool := (.node gPool2p23_pool23_part_0037
    gPool2p23_pool23_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0046 : BasePool := (.leaf ⟨((-2975,
    3740, 3400), (-3556, 1255, -4492), (-3592, -4340, 1631)), 3, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0047 : BasePool := (.leaf ⟨((-2615,
    -4960, 1720), (2144, 745, 5408), (-4792, 3040, 1481)), 3, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0048 : BasePool := (.node gPool2p23_pool23_part_0046
    gPool2p23_pool23_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0049 : BasePool := (.leaf ⟨((2273,
    5320, -964), (4760, -2465, -2380), (-2564, 140, -5273)), 3, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0050 : BasePool := (.leaf ⟨((1225, 3200,
    -4760), (-2368, -4151, -3400), (-5224, 2632, 425)), 3, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0051 : BasePool := (.node gPool2p23_pool23_part_0049
    gPool2p23_pool23_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0052 : BasePool := (.node gPool2p23_pool23_part_0048
    gPool2p23_pool23_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0053 : BasePool := (.leaf ⟨((-479, 872, -5780), (3880,
    4385,
    340), (4372, -3796, -935)), 3, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0054 : BasePool := (.leaf ⟨((-473,
    -5836, 340), (-5164, 577, 2720), (-2740, -80, -5185)), 3, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0055 : BasePool := (.node gPool2p23_pool23_part_0053
    gPool2p23_pool23_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0056 : BasePool := (.leaf ⟨((457,
    -5176, -2720), (-5576, -1207, 1360), (-1760, 2480, -5015)), 3, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0057 : BasePool := (.leaf ⟨((1097,
    3304, -4720), (3304, -4297, -2240), (-4720, -2240, -2665)), 3, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0058 : BasePool := (.node gPool2p23_pool23_part_0056
    gPool2p23_pool23_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0059 : BasePool := (.node gPool2p23_pool23_part_0055
    gPool2p23_pool23_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0060 : BasePool := (.node gPool2p23_pool23_part_0052
    gPool2p23_pool23_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0061 : BasePool := (.node gPool2p23_pool23_part_0045
    gPool2p23_pool23_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0062 : BasePool := (.node gPool2p23_pool23_part_0030
    gPool2p23_pool23_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0063 : BasePool := (.leaf ⟨((4223, -4064, -220), (1936,
    1727, 5260), (-3580, -3860, 2585)),
    3, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0064 : BasePool := (.leaf ⟨((1591, -1888, 5320), (5600,
    1225, -1240), (-712, 5416, 2135)), 3, 4, 8,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0065 : BasePool := (.node gPool2p23_pool23_part_0063
    gPool2p23_pool23_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0066 : BasePool := (.leaf ⟨((-2327, 4736, 2560), (-4736,
    -3127, 1480), (2560, -1480, 5065)), 3, 4, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0067 : BasePool := (.leaf ⟨((-4865, 320, -3260), (848,
    5761,
    -700), (3164, -1052, -4825)), 3, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0068 : BasePool := (.node gPool2p23_pool23_part_0066
    gPool2p23_pool23_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0069 : BasePool := (.node gPool2p23_pool23_part_0065
    gPool2p23_pool23_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0070 : BasePool := (.leaf ⟨((2497, 5204, -1040), (1396,
    -1753, -5420), (-5120, 2060, -1985)), 3, 4,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0071 : BasePool := (.leaf ⟨((1375, 5000, 2740), (5528,
    -479,
    -1900), (-1396, 3028, -4825)), 3, 4, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0072 : BasePool := (.node gPool2p23_pool23_part_0070
    gPool2p23_pool23_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0073 : BasePool := (.leaf ⟨((3041, -2888, 4100), (-5000,
    -1375, 2740), (-388, -4916, -3175)), 3, 4,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0074 : BasePool := (.leaf ⟨((-1207, -3824, 4280), (-4624,
    -1943, -3040), (3400, -4000, -2615)), 3, 4,
    17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0075 : BasePool := (.node gPool2p23_pool23_part_0073
    gPool2p23_pool23_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0076 : BasePool := (.node gPool2p23_pool23_part_0072
    gPool2p23_pool23_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0077 : BasePool := (.node gPool2p23_pool23_part_0069
    gPool2p23_pool23_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0078 : BasePool := (.leaf ⟨((985, 1484, -5588), (-4340,
    3935, 280), (3820, 4088,
    1759)), 3, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0079 : BasePool := (.leaf ⟨((-2975, -5032, -476), (5000,
    -2849, -1132), (740, -980, 5735)),
    3, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0080 : BasePool := (.node gPool2p23_pool23_part_0078
    gPool2p23_pool23_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0081 : BasePool := (.leaf ⟨((1825, -2068, 5176), (1900,
    5351, 1468), (-5240, 1220, 2335)),
    3, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0082 : BasePool := (.leaf ⟨((-2335, 3460, -4120), (3260,
    -2663, -4084), (-4280, -3916, -863)), 3,
    5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0083 : BasePool := (.node gPool2p23_pool23_part_0081
    gPool2p23_pool23_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0084 : BasePool := (.node gPool2p23_pool23_part_0080
    gPool2p23_pool23_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0085 : BasePool := (.leaf ⟨((-4375, 1216, -3712), (-2240,
    3785, 3880), (3200, 4312,
    -2359)), 3, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0086 : BasePool := (.leaf ⟨((1055, -5756, 392), (1540,
    665,
    5620), (-5560, -908, 1631)),
    3, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0087 : BasePool := (.node gPool2p23_pool23_part_0085
    gPool2p23_pool23_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0088 : BasePool := (.leaf ⟨((-2465, 4340, -3080), (2380,
    -2137, -4916), (-4760, -3316,
    -863)), 3, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0089 : BasePool := (.leaf ⟨((1225, -2368, 5224), (-3200,
    4151, 2632), (-4760, -3400,
    -425)), 3, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0090 : BasePool := (.node gPool2p23_pool23_part_0088
    gPool2p23_pool23_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0091 : BasePool := (.node gPool2p23_pool23_part_0087
    gPool2p23_pool23_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0092 : BasePool := (.node gPool2p23_pool23_part_0084
    gPool2p23_pool23_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0093 : BasePool := (.node gPool2p23_pool23_part_0077
    gPool2p23_pool23_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0094 : BasePool := (.leaf ⟨((4135, -3700, 1900), (3020,
    4513, 2216), (-2860, -584, 5087)), 3, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0095 : BasePool := (.leaf ⟨((3175, -268, 4924), (3700,
    4001,
    -2168), (-3260, 4280, 2335)), 3, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0096 : BasePool := (.node gPool2p23_pool23_part_0094
    gPool2p23_pool23_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0097 : BasePool := (.leaf ⟨((4135, -4084, -788), (2860,
    1985, 4720), (-3020, -3712, 3391)), 3, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0098 : BasePool := (.leaf ⟨((425, 136, -5848), (760,
    -5815,
    -80), (-5800, -752, -439)), 3, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0099 : BasePool := (.node gPool2p23_pool23_part_0097
    gPool2p23_pool23_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0100 : BasePool := (.node gPool2p23_pool23_part_0096
    gPool2p23_pool23_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0101 : BasePool := (.leaf ⟨((2215, 2636, -4748), (340,
    -5185, -2720), (-5420, 752, -2111)), 3, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0102 : BasePool := (.leaf ⟨((5185, -2740, -80), (-340,
    -473,
    -5836), (2720, 5164, -577)), 3, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0103 : BasePool := (.node gPool2p23_pool23_part_0101
    gPool2p23_pool23_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0104 : BasePool := (.leaf ⟨((2137, 4916, -2380), (-3316,
    -863, -4760), (-4340, 3080, 2465)), 4, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0105 : BasePool := (.leaf ⟨((-2849, -5032, 980), (-5000,
    2975,
    740), (-1132, -476, -5735)), 4, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0106 : BasePool := (.node gPool2p23_pool23_part_0104
    gPool2p23_pool23_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0107 : BasePool := (.node gPool2p23_pool23_part_0103
    gPool2p23_pool23_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0108 : BasePool := (.node gPool2p23_pool23_part_0100
    gPool2p23_pool23_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0109 : BasePool := (.leaf ⟨((-5665, 1480,
    340), (-88, 991, -5780), (-1516, -5588, -935)), 4, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0110 : BasePool := (.leaf ⟨((-3415, 280, -4760),
    (4648, -1111, -3400), (-1064, -5752, 425)), 4, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0111 : BasePool := (.node gPool2p23_pool23_part_0109
    gPool2p23_pool23_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0112 : BasePool := (.leaf ⟨((1255, 4340, 3740),
    (-4492, -1631, 3400), (3556, -3592, 2975)), 4, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0113 : BasePool := (.leaf ⟨((-1207, 4624, 3400),
    (-1424, -3607, 4400), (5560, 80, 1865)), 4, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0114 : BasePool := (.node gPool2p23_pool23_part_0112
    gPool2p23_pool23_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0115 : BasePool := (.node gPool2p23_pool23_part_0111
    gPool2p23_pool23_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0116 : BasePool := (.leaf ⟨((-1601, -5068,
    2480), (5420, -665, 2140), (-1568, 2876, 4865)), 4, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0117 : BasePool := (.leaf ⟨((73, 5864, 80), (-536,
    -73, 5840), (5840, -80, 535)), 4, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0118 : BasePool := (.node gPool2p23_pool23_part_0116
    gPool2p23_pool23_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0119 : BasePool := (.leaf ⟨((1895, 3460, -4340), (4228,
    -3871, -1240), (-3596, -2728, -3745)), 4, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0120 : BasePool := (.leaf ⟨((289, -5848, -340), (-1880,
    -415, 5540), (-5548, -164, -1895)), 4, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0121 : BasePool := (.node gPool2p23_pool23_part_0119
    gPool2p23_pool23_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0122 : BasePool := (.node gPool2p23_pool23_part_0118
    gPool2p23_pool23_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0123 : BasePool := (.node gPool2p23_pool23_part_0115
    gPool2p23_pool23_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0124 : BasePool := (.node gPool2p23_pool23_part_0108
    gPool2p23_pool23_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0125 : BasePool := (.node gPool2p23_pool23_part_0093
    gPool2p23_pool23_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0126 : BasePool := (.node gPool2p23_pool23_part_0062
    gPool2p23_pool23_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0127 : BasePool := (.leaf ⟨((-1591, 712, -5600), (5320,
    2135, -1240), (1888, -5416, -1225)), 4, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0128 : BasePool := (.leaf ⟨((-5215, 2680, -140), (-2648,
    -5089, 1220), (436, 1148, 5735)), 4, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0129 : BasePool := (.node gPool2p23_pool23_part_0127
    gPool2p23_pool23_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0130 : BasePool := (.leaf ⟨((-65, 5360, -2380), (-4576,
    -1535, -3332), (-3668, 1820, 4199)), 4, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0131 : BasePool := (.leaf ⟨((1895, -5540, 340), (164,
    415,
    5848), (-5548, -1880, 289)), 4, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0132 : BasePool := (.node gPool2p23_pool23_part_0130
    gPool2p23_pool23_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0133 : BasePool := (.node gPool2p23_pool23_part_0129
    gPool2p23_pool23_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0134 : BasePool := (.leaf ⟨((2999, 4720, 1768), (-3568,
    535,
    4624), (3560, -3440, 3145)), 4, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0135 : BasePool := (.leaf ⟨((-257, 5840, 476), (-5600,
    -385,
    1700), (1724, -380, 5593)), 4, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0136 : BasePool := (.node gPool2p23_pool23_part_0134
    gPool2p23_pool23_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0137 : BasePool := (.leaf ⟨((1255, 5540, 1460), (-5596,
    865,
    1528), (1228, -1720, 5471)), 4, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0138 : BasePool := (.leaf ⟨((-1825,
    -5240, 1900), (5176, -2335, -1468), (2068, 1220, 5351)), 4, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0139 : BasePool := (.node gPool2p23_pool23_part_0137
    gPool2p23_pool23_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0140 : BasePool := (.node gPool2p23_pool23_part_0136
    gPool2p23_pool23_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0141 : BasePool := (.node gPool2p23_pool23_part_0133
    gPool2p23_pool23_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0142 : BasePool := (.leaf ⟨((-3017, -2680, 4256), (5000,
    -2135, 2200), (544, 4760, 3383)), 4, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0143 : BasePool := (.leaf ⟨((-1537, -5660, 16), (-3580,
    985,
    4540), (-4384, 1180, -3713)), 4, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0144 : BasePool := (.node gPool2p23_pool23_part_0142
    gPool2p23_pool23_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0145 : BasePool := (.leaf ⟨((2377, 5000, -1936), (5240,
    -2615, -320), (-1136, -1600, -5527)), 4, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0146 : BasePool := (.leaf ⟨((-935, 3740, -4420), (5764,
    1025, -352), (548, -4400, -3839)), 4, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0147 : BasePool := (.node gPool2p23_pool23_part_0145
    gPool2p23_pool23_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0148 : BasePool := (.node gPool2p23_pool23_part_0144
    gPool2p23_pool23_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0149 : BasePool := (.leaf ⟨((4903, -2140, -2404), (380,
    4735, -3440), (3196, 2720, 4097)), 4, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0150 : BasePool := (.leaf ⟨((5089, -2680, 1148), (-2648,
    -5215, -436), (1220, -140, -5735)), 4, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0151 : BasePool := (.node gPool2p23_pool23_part_0149
    gPool2p23_pool23_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0152 : BasePool := (.leaf ⟨((1921, 2720, -4828), (3728,
    -4415, -1004), (-4100, -2740, -3175)), 4, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0153 : BasePool := (.leaf ⟨((3689, -4352, 1360), (-3200,
    -1225, 4760), (-3248, -3736, -3145)), 4, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0154 : BasePool := (.node gPool2p23_pool23_part_0152
    gPool2p23_pool23_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0155 : BasePool := (.node gPool2p23_pool23_part_0151
    gPool2p23_pool23_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0156 : BasePool := (.node gPool2p23_pool23_part_0148
    gPool2p23_pool23_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0157 : BasePool := (.node gPool2p23_pool23_part_0141
    gPool2p23_pool23_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0158 : BasePool := (.leaf ⟨((-1631, -4492, -3400), (4340,
    1255, -3740), (3592, -3556,
    2975)), 4, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0159 : BasePool := (.leaf ⟨((-289, 952, -5780), (-5000,
    2975, 740), (3052, 4964, 665)), 4,
    4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0160 : BasePool := (.node gPool2p23_pool23_part_0158
    gPool2p23_pool23_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0161 : BasePool := (.leaf ⟨((3481, -4708, -340), (-4540,
    -3455, 1360), (-1292, -544, -5695)),
    4, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0162 : BasePool := (.leaf ⟨((-2201, 4868, 2420), (-1060,
    -2945, 4960), (5332, 1424, 1985)), 4, 4, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0163 : BasePool := (.node gPool2p23_pool23_part_0161
    gPool2p23_pool23_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0164 : BasePool := (.node gPool2p23_pool23_part_0160
    gPool2p23_pool23_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0165 : BasePool := (.leaf ⟨((3007, -976, 4940), (5024,
    193,
    -3020), (340, 5780, 935)), 4, 4,
    5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0166 : BasePool := (.leaf ⟨((-1313, -1816, 5420), (-4216,
    4063, 340), (-3860, -3820, -2215)), 4, 4, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0167 : BasePool := (.node gPool2p23_pool23_part_0165
    gPool2p23_pool23_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0168 : BasePool := (.leaf ⟨((2377, -1936, 5000), (1136,
    5527, 1600), (-5240, 320, 2615)), 4, 4, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0169 : BasePool := (.leaf ⟨((-5273, 2564, 140), (964,
    2273,
    -5320), (-2380, -4760, -2465)), 4, 4, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0170 : BasePool := (.node gPool2p23_pool23_part_0168
    gPool2p23_pool23_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0171 : BasePool := (.node gPool2p23_pool23_part_0167
    gPool2p23_pool23_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0172 : BasePool := (.node gPool2p23_pool23_part_0164
    gPool2p23_pool23_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0173 : BasePool := (.leaf ⟨((2497, 5204, 1040), (1396,
    -1753, 5420), (5120, -2060,
    -1985)), 4, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0174 : BasePool := (.leaf ⟨((-4063, -2516, 3400), (-2284,
    -2663, -4700), (3560, -4580,
    865)), 4, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0175 : BasePool := (.node gPool2p23_pool23_part_0173
    gPool2p23_pool23_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0176 : BasePool := (.leaf ⟨((-2471, 5228, 980), (4940,
    1855,
    2560), (1972, 1904,
    -5185)), 4, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0177 : BasePool := (.leaf ⟨((-1055, -2104, 5372), (4840,
    -3295, -340), (3140, 4372,
    2329)), 4, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0178 : BasePool := (.node gPool2p23_pool23_part_0176
    gPool2p23_pool23_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0179 : BasePool := (.node gPool2p23_pool23_part_0175
    gPool2p23_pool23_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0180 : BasePool := (.leaf ⟨((2215, -340, 5420), (-3820,
    4063, 1816),
    (-3860, -4216, 1313)), 4, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0181 : BasePool := (.leaf ⟨((1975, 5096, -2128), (-4760,
    425, -3400),
    (-2800, 2872, 4279)), 4, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0182 : BasePool := (.node gPool2p23_pool23_part_0180
    gPool2p23_pool23_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0183 : BasePool := (.leaf ⟨((-5065, 1480, 2560), (-1480,
    3127,
    -4736), (-2560, -4736, -2327)), 4, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0184 : BasePool := (.leaf ⟨((2215, 4748, 2636), (5420,
    -2111,
    -752), (340, 2720, -5185)), 4, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0185 : BasePool := (.node gPool2p23_pool23_part_0183
    gPool2p23_pool23_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0186 : BasePool := (.node gPool2p23_pool23_part_0182
    gPool2p23_pool23_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0187 : BasePool := (.node gPool2p23_pool23_part_0179
    gPool2p23_pool23_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0188 : BasePool := (.node gPool2p23_pool23_part_0172
    gPool2p23_pool23_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0189 : BasePool := (.node gPool2p23_pool23_part_0157
    gPool2p23_pool23_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0190 : BasePool := (.leaf ⟨((-935, 5780, -340), (-3020,
    -193, 5024), (4940, 976, 3007)), 4, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0191 : BasePool := (.leaf ⟨((-1535,
    5360, 1820), (-4480, -2303, 3004), (3460, -604, 4697)), 4, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0192 : BasePool := (.node gPool2p23_pool23_part_0190
    gPool2p23_pool23_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0193 : BasePool := (.leaf ⟨((-1535, -4636, 3248), (3460,
    1895, 4340), (-4480, 3052, 2239)), 4, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0194 : BasePool := (.leaf ⟨((-765, -3570, 4590), (-5610,
    -765, -1530), (1530, -4590, -3315)), 0, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0195 : BasePool := (.node gPool2p23_pool23_part_0193
    gPool2p23_pool23_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0196 : BasePool := (.node gPool2p23_pool23_part_0192
    gPool2p23_pool23_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0197 : BasePool := (.leaf ⟨((-3565, -1610, -4370), (3910,
    1955, -3910), (2530, -5290, -115)), 4, 0, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0198 : BasePool := (.leaf ⟨((115, 5750, 1150), (5750,
    115,
    -1150), (-1150, 1150, -5635)), 3, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0199 : BasePool := (.node gPool2p23_pool23_part_0197
    gPool2p23_pool23_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0200 : BasePool := (.leaf ⟨((-5287, 2380, 884), (2516,
    5185,
    1088), (-340, 1360, -5695)), 3, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0201 : BasePool := (.leaf ⟨((-4163, -1334, -3910),
    (-2530,
    -3565, 3910), (-3266, 4462, 1955)), 2, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0202 : BasePool := (.node gPool2p23_pool23_part_0200
    gPool2p23_pool23_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0203 : BasePool := (.node gPool2p23_pool23_part_0199
    gPool2p23_pool23_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0204 : BasePool := (.node gPool2p23_pool23_part_0196
    gPool2p23_pool23_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0205 : BasePool := (.leaf ⟨((-2205, -2910, 4590), (3690,
    2835, 3570), (-3990, 4230, 765)),
    0, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0206 : BasePool := (.leaf ⟨((-2355, -2790, 4590), (5310,
    -1965, 1530), (810, 4770, 3315)), 0, 0, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0207 : BasePool := (.node gPool2p23_pool23_part_0205
    gPool2p23_pool23_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0208 : BasePool := (.leaf ⟨((115, 506, 5842), (-2530,
    -5267,
    506), (5290, -2530, 115)), 3, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0209 : BasePool := (.leaf ⟨((425, 3400, 4760), (-5576,
    -1207, 1360), (1768, -4624, 3145)), 3, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0210 : BasePool := (.node gPool2p23_pool23_part_0208
    gPool2p23_pool23_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0211 : BasePool := (.node gPool2p23_pool23_part_0207
    gPool2p23_pool23_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0212 : BasePool := (.leaf ⟨((765, -1530, -5610), (102,
    5661,
    -1530), (5814, 102, 765)), 0, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0213 : BasePool := (.leaf ⟨((-2205, -2910, -4590), (3690,
    2835, -3570), (3990, -4230, 765)), 0, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0214 : BasePool := (.node gPool2p23_pool23_part_0212
    gPool2p23_pool23_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0215 : BasePool := (.leaf ⟨((-3315, 1530, 4590), (-3330,
    3315, -3510), (-3510, -4590, -1005)), 0, 0, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0216 : BasePool := (.leaf ⟨((675, 3510, -4650), (-1950,
    -4275, -3510), (-5490, 1950, 675)), 0, 0, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0217 : BasePool := (.node gPool2p23_pool23_part_0215
    gPool2p23_pool23_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0218 : BasePool := (.node gPool2p23_pool23_part_0214
    gPool2p23_pool23_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0219 : BasePool := (.node gPool2p23_pool23_part_0211
    gPool2p23_pool23_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0220 : BasePool := (.node gPool2p23_pool23_part_0204
    gPool2p23_pool23_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0221 : BasePool := (.leaf ⟨((-765, -4590, 3570), (-1290,
    3645, 4410),
    (-5670, -210, -1485)), 0, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0222 : BasePool := (.leaf ⟨((-1955, 5474, -782), (5290,
    2093, 1426), (1610,
    -230, -5635)), 3, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0223 : BasePool := (.node gPool2p23_pool23_part_0221
    gPool2p23_pool23_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0224 : BasePool := (.leaf ⟨((-2205, 2910, -4590), (-3690,
    2835, 3570), (3990,
    4230, 765)), 0, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0225 : BasePool := (.leaf ⟨((765, 5310, -2370), (-5610,
    45,
    -1710), (-1530, 2490,
    5085)), 0, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0226 : BasePool := (.node gPool2p23_pool23_part_0224
    gPool2p23_pool23_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0227 : BasePool := (.node gPool2p23_pool23_part_0223
    gPool2p23_pool23_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0228 : BasePool := (.leaf ⟨((-4531, 1150, 3542), (1610,
    5635, 230), (-3358,
    1150, -4669)), 3, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0229 : BasePool := (.leaf ⟨((3553, -1496, -4420), (3400,
    -2975, 3740), (-3196, -4828,
    -935)), 2, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0230 : BasePool := (.node gPool2p23_pool23_part_0228
    gPool2p23_pool23_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0231 : BasePool := (.leaf ⟨((4777, -3400, -136), (136,
    425,
    -5848), (3400, 4760,
    425)), 4, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0232 : BasePool := (.leaf ⟨((1965, 4410, -3330), (5490,
    -1155, 1710), (630, -3690, -4515)),
    0, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0233 : BasePool := (.node gPool2p23_pool23_part_0231
    gPool2p23_pool23_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0234 : BasePool := (.node gPool2p23_pool23_part_0230
    gPool2p23_pool23_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0235 : BasePool := (.node gPool2p23_pool23_part_0227
    gPool2p23_pool23_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0236 : BasePool := (.leaf ⟨((-3427, 4370, -1886), (2714,
    -115, -5198),
    (-3910, -3910, -1955)), 2, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0237 : BasePool := (.leaf ⟨((-3815, -4180, 1540), (-1540,
    -665, -5620),
    (4180, -4060, -665)), 3, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0238 : BasePool := (.node gPool2p23_pool23_part_0236
    gPool2p23_pool23_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0239 : BasePool := (.leaf ⟨((-1865, 80, -5560), (5360,
    -1535,
    -1820), (-1480, -5660, 415)), 4, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0240 : BasePool := (.leaf ⟨((-2975, -1240, -4900),
    (-4760,
    -1225,
    3200), (-1700, 5600, -385)), 4, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0241 : BasePool := (.node gPool2p23_pool23_part_0239
    gPool2p23_pool23_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0242 : BasePool := (.node gPool2p23_pool23_part_0238
    gPool2p23_pool23_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0243 : BasePool := (.leaf ⟨((-765, 1530, -5610),
    (-5730, 765, 990), (990, 5610, 1395)), 0, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0244 : BasePool := (.leaf ⟨((-4275, 3510, 1950), (-1950,
    675,
    -5490), (-3510, -4650, 675)), 0, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0245 : BasePool := (.node gPool2p23_pool23_part_0243
    gPool2p23_pool23_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0246 : BasePool := (.leaf ⟨((765, -5310, 2370), (5610,
    45,
    -1710), (1530, 2490, 5085)), 0, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0247 : BasePool := (.leaf ⟨((-2215, -340, -5420), (5380,
    -935,
    -2140), (-740, -5780, 665)), 2, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0248 : BasePool := (.node gPool2p23_pool23_part_0246
    gPool2p23_pool23_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0249 : BasePool := (.node gPool2p23_pool23_part_0245
    gPool2p23_pool23_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0250 : BasePool := (.node gPool2p23_pool23_part_0242
    gPool2p23_pool23_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0251 : BasePool := (.node gPool2p23_pool23_part_0235
    gPool2p23_pool23_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0252 : BasePool := (.node gPool2p23_pool23_part_0220
    gPool2p23_pool23_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0253 : BasePool := (.node gPool2p23_pool23_part_0189
    gPool2p23_pool23_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0254 : BasePool := (.node gPool2p23_pool23_part_0126
    gPool2p23_pool23_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0255 : BasePool := (.leaf ⟨((1255, 5540, -1460), (4340,
    -1895, -3460), (-3740, -340, -4505)), 3, 0, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0256 : BasePool := (.leaf ⟨((5015, -2720, 1360), (3040,
    4415, -2380), (80, 2740, 5185)), 4, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0257 : BasePool := (.node gPool2p23_pool23_part_0255
    gPool2p23_pool23_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0258 : BasePool := (.leaf ⟨((-1533, -2394, -5130),
    (-5130,
    2835, 210), (2394, 4542, -2835)), 0, 1, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0259 : BasePool := (.leaf ⟨((45, 2490, 5310), (3462,
    4275,
    -2034), (-4734, 3150, -1437)), 0, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0260 : BasePool := (.node gPool2p23_pool23_part_0258
    gPool2p23_pool23_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0261 : BasePool := (.node gPool2p23_pool23_part_0257
    gPool2p23_pool23_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0262 : BasePool := (.leaf ⟨((4995, 990, 2910), (-1458,
    -4125, 3906), (2706, -4050, -3267)), 0, 2,
    10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0263 : BasePool := (.leaf ⟨((-3069, 1530, -4758), (3510,
    -3315, -3330), (-3558, -4590, 819)), 0, 3, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0264 : BasePool := (.node gPool2p23_pool23_part_0262
    gPool2p23_pool23_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0265 : BasePool := (.leaf ⟨((5715, -270, 1290), (1314,
    723,
    -5670), (102, 5814, 765)), 0, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0266 : BasePool := (.leaf ⟨((4275, 546, -3978), (1950,
    4797,
    2754), (3510, -3330, 3315)), 0, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0267 : BasePool := (.node gPool2p23_pool23_part_0265
    gPool2p23_pool23_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0268 : BasePool := (.node gPool2p23_pool23_part_0264
    gPool2p23_pool23_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0269 : BasePool := (.node gPool2p23_pool23_part_0261
    gPool2p23_pool23_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0270 : BasePool := (.leaf ⟨((-765, -990, -5730), (4590,
    -3651, 18), (-3570, -4482, 1251)), 0, 6,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0271 : BasePool := (.leaf ⟨((1965, -4410, 3330), (-5490,
    -1155, 1710), (-630, -3690, -4515)), 0, 0, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0272 : BasePool := (.node gPool2p23_pool23_part_0270
    gPool2p23_pool23_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0273 : BasePool := (.leaf ⟨((-2215, -740, 5380), (-5420,
    665, -2140), (-340, -5780, -935)), 4, 0, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0274 : BasePool := (.leaf ⟨((-2615, -1720, -4960),
    (-1160,
    -5215, 2420), (-5120, 2060, 1985)), 4, 0, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0275 : BasePool := (.node gPool2p23_pool23_part_0273
    gPool2p23_pool23_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0276 : BasePool := (.node gPool2p23_pool23_part_0272
    gPool2p23_pool23_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0277 : BasePool := (.leaf ⟨((-985, 1180, -5660), (140,
    -5735, -1220), (-5780, -340, 935)),
    4, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0278 : BasePool := (.leaf ⟨((2975, -3740, 3400), (3740,
    -1025, -4400), (3400, 4400, 1865)), 4, 0,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0279 : BasePool := (.node gPool2p23_pool23_part_0277
    gPool2p23_pool23_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0280 : BasePool := (.leaf ⟨((819, -3558, -4590), (-4758,
    -3069, 1530), (-3330, 3510, -3315)), 0,
    1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0281 : BasePool := (.leaf ⟨((-2637, 3834, 3570), (2790,
    -2355, 4590), (4434, 3762, -765)), 0, 1, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0282 : BasePool := (.node gPool2p23_pool23_part_0280
    gPool2p23_pool23_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0283 : BasePool := (.node gPool2p23_pool23_part_0279
    gPool2p23_pool23_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0284 : BasePool := (.node gPool2p23_pool23_part_0276
    gPool2p23_pool23_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0285 : BasePool := (.node gPool2p23_pool23_part_0269
    gPool2p23_pool23_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0286 : BasePool := (.leaf ⟨((5757, -774, -810), (810,
    5805,
    210), (774,
    -318, 5805)), 0, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0287 : BasePool := (.leaf ⟨((-4275, 450, -3990), (4014,
    627,
    -4230), (102, -5814,
    -765)), 0, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0288 : BasePool := (.node gPool2p23_pool23_part_0286
    gPool2p23_pool23_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0289 : BasePool := (.leaf ⟨((1629, 3990, -3978), (5610,
    -765, 1530), (522, -4230,
    -4029)), 0, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0290 : BasePool := (.leaf ⟨((723, -270, 5814), (-1314,
    -5715, -102), (5670, -1290, -765)),
    0, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0291 : BasePool := (.node gPool2p23_pool23_part_0289
    gPool2p23_pool23_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0292 : BasePool := (.node gPool2p23_pool23_part_0288
    gPool2p23_pool23_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0293 : BasePool := (.leaf ⟨((3645, -210, -4590), (-3678,
    -3645, -2754), (-2754,
    4590, -2397)), 0, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0294 : BasePool := (.leaf ⟨((675, -3510, 4650), (-3222,
    -4125, -2646), (4854, -2250,
    -2403)), 0, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0295 : BasePool := (.node gPool2p23_pool23_part_0293
    gPool2p23_pool23_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0296 : BasePool := (.leaf ⟨((2019, -5310, -1458), (4590,
    765, 3570), (-3042,
    -2370, 4419)), 0, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0297 : BasePool := (.leaf ⟨((3651, 990, -4482), (4590,
    -765,
    3570), (18, -5730,
    -1251)), 0, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0298 : BasePool := (.node gPool2p23_pool23_part_0296
    gPool2p23_pool23_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0299 : BasePool := (.node gPool2p23_pool23_part_0295
    gPool2p23_pool23_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0300 : BasePool := (.node gPool2p23_pool23_part_0292
    gPool2p23_pool23_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0301 : BasePool := (.leaf ⟨((1155, 3690, -4410), (5418,
    -2205,
    -426), (-1926, -3990, -3843)), 0, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0302 : BasePool := (.leaf ⟨((-5661, 630, -1398), (-1530,
    -1965,
    5310), (102, 5490, 2061)), 0, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0303 : BasePool := (.node gPool2p23_pool23_part_0301
    gPool2p23_pool23_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0304 : BasePool := (.leaf ⟨((3645, 210, 4590), (3678,
    -3645,
    -2754), (2754, 4590, -2397)), 0, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0305 : BasePool := (.leaf ⟨((819, -4590, 3558), (-3330,
    -3315,
    -3510), (4758, -1530, -3069)), 0, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0306 : BasePool := (.node gPool2p23_pool23_part_0304
    gPool2p23_pool23_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0307 : BasePool := (.node gPool2p23_pool23_part_0303
    gPool2p23_pool23_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0308 : BasePool := (.leaf ⟨((-573, 5670, -1386),
    (-1386, -1485, -5502), (-5670, -210, 1485)), 0, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0309 : BasePool := (.leaf ⟨((-2733, 4230, -3006),
    (5094, 2835, -642), (990, -2910, -4995)), 0, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0310 : BasePool := (.node gPool2p23_pool23_part_0308
    gPool2p23_pool23_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0311 : BasePool := (.leaf ⟨((-1827, -810, -5514),
    (4986, 2355, -1998), (2490, -5310, -45)), 0, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0312 : BasePool := (.leaf ⟨((4653, -3510, -654), (54,
    -1005, 5778), (-3570, -4590, -765)), 0, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0313 : BasePool := (.node gPool2p23_pool23_part_0311
    gPool2p23_pool23_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0314 : BasePool := (.node gPool2p23_pool23_part_0310
    gPool2p23_pool23_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0315 : BasePool := (.node gPool2p23_pool23_part_0307
    gPool2p23_pool23_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0316 : BasePool := (.node gPool2p23_pool23_part_0300
    gPool2p23_pool23_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0317 : BasePool := (.node gPool2p23_pool23_part_0285
    gPool2p23_pool23_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0318 : BasePool := (.leaf ⟨((-3789, -2370, -3798),
    (-2910,
    5085, -270), (3402, 1710, -4461)), 0, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0319 : BasePool := (.leaf ⟨((3651, -990, 4482), (-4590,
    -765, 3570), (-18, -5730, -1251)), 0, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0320 : BasePool := (.node gPool2p23_pool23_part_0318
    gPool2p23_pool23_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0321 : BasePool := (.leaf ⟨((2349, -2910, 4518), (-5070,
    -2835, 810), (1782, -4230, -3651)), 0, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0322 : BasePool := (.leaf ⟨((2403, -5310, -654), (-5346,
    -2355, -522), (210, 810, -5805)), 0, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0323 : BasePool := (.node gPool2p23_pool23_part_0321
    gPool2p23_pool23_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0324 : BasePool := (.node gPool2p23_pool23_part_0320
    gPool2p23_pool23_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0325 : BasePool := (.leaf ⟨((-3213, 630, -4866), (3366,
    4515, -1638), (3570, -3690, -2835)), 0, 3,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0326 : BasePool := (.leaf ⟨((-2637, -3834, -3570),
    (-2790,
    -2355, 4590), (-4434, 3762, -765)), 0, 4, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0327 : BasePool := (.node gPool2p23_pool23_part_0325
    gPool2p23_pool23_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0328 : BasePool := (.leaf ⟨((675, -4650, 3510), (-4854,
    -2403, -2250), (3222, -2646, -4125)), 0, 4,
    5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0329 : BasePool := (.leaf ⟨((-5661, 1398, 630), (-102,
    2061,
    -5490), (-1530, -5310, -1965)), 0, 4, 17,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0330 : BasePool := (.node gPool2p23_pool23_part_0328
    gPool2p23_pool23_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0331 : BasePool := (.node gPool2p23_pool23_part_0327
    gPool2p23_pool23_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0332 : BasePool := (.node gPool2p23_pool23_part_0324
    gPool2p23_pool23_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0333 : BasePool := (.leaf ⟨((-3315, -3330, 3510), (2754,
    -4797, -1950), (3978, 546,
    4275)), 0, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0334 : BasePool := (.leaf ⟨((-1485, -1386, -5502), (5670,
    -573, -1386), (-210, -5670,
    1485)), 0, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0335 : BasePool := (.node gPool2p23_pool23_part_0333
    gPool2p23_pool23_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0336 : BasePool := (.leaf ⟨((-675, -5598, 1614), (5490,
    -1155, -1710), (1950,
    1314, 5373)), 0, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0337 : BasePool := (.leaf ⟨((-765, -5778, 654), (-4590,
    1005, 3510), (-3570, -54,
    -4653)), 0, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0338 : BasePool := (.node gPool2p23_pool23_part_0336
    gPool2p23_pool23_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0339 : BasePool := (.node gPool2p23_pool23_part_0335
    gPool2p23_pool23_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0340 : BasePool := (.leaf ⟨((-4865, 2980, -1360), (-3268,
    -4249, 2380),
    (224, 2732, 5185)), 2, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0341 : BasePool := (.leaf ⟨((-1193, -5624, 1160), (-2824,
    -457, -5120), (5000,
    -1600, -2615)), 2, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0342 : BasePool := (.node gPool2p23_pool23_part_0340
    gPool2p23_pool23_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0343 : BasePool := (.leaf ⟨((-935, -5660, 1220), (3196,
    -1535, -4672),
    (4828, -80, 3329)), 2, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0344 : BasePool := (.leaf ⟨((-5441, 2188, 80), (1900,
    4825,
    -2740), (-1088,
    -2516, -5185)), 2, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0345 : BasePool := (.node gPool2p23_pool23_part_0343
    gPool2p23_pool23_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0346 : BasePool := (.node gPool2p23_pool23_part_0342
    gPool2p23_pool23_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0347 : BasePool := (.node gPool2p23_pool23_part_0339
    gPool2p23_pool23_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0348 : BasePool := (.node gPool2p23_pool23_part_0332
    gPool2p23_pool23_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0349 : BasePool := (.leaf ⟨((2377, -1136, 5240),
    (1936, 5527, 320), (-5000, 1600, 2615)), 2, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0350 : BasePool := (.leaf ⟨((2431, 5092, -1600), (-4420,
    935, -3740), (-2992, 2756, 4225)), 2, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0351 : BasePool := (.node gPool2p23_pool23_part_0349
    gPool2p23_pool23_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0352 : BasePool := (.leaf ⟨((-1705, 632, -5576), (5560,
    -599, -1768), (-760, -5800, -425)), 2, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0353 : BasePool := (.leaf ⟨((4385, -3880, 340), (3400,
    4063,
    2516), (-1900, -1684, 5287)), 2, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0354 : BasePool := (.node gPool2p23_pool23_part_0352
    gPool2p23_pool23_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0355 : BasePool := (.node gPool2p23_pool23_part_0351
    gPool2p23_pool23_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0356 : BasePool := (.leaf ⟨((1025, -5632, 1276),
    (-4400, -1601, -3532), (3740, -340, -4505)), 2, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0357 : BasePool := (.leaf ⟨((1097, 4720, -3304),
    (-4720, 2665, 2240), (3304, 2240, 4297)), 3, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0358 : BasePool := (.node gPool2p23_pool23_part_0356
    gPool2p23_pool23_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0359 : BasePool := (.leaf ⟨((-4385, 3860, 520),
    (-1684, -2585, 4988), (3512, 3580, 3041)), 3, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0360 : BasePool := (.leaf ⟨((863, 5800, 116), (-5800,
    865, -100), (-116, -100, 5863)), 3, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0361 : BasePool := (.node gPool2p23_pool23_part_0359
    gPool2p23_pool23_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0362 : BasePool := (.node gPool2p23_pool23_part_0358
    gPool2p23_pool23_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0363 : BasePool := (.node gPool2p23_pool23_part_0355
    gPool2p23_pool23_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0364 : BasePool := (.leaf ⟨((-1063, -980,
    5684), (-980, -5665, -1160), (5684, -1160, 863)), 3, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0365 : BasePool := (.leaf ⟨((-5705, -1240, -560),
    (-296, -1225, 5728), (-1328, 5600, 1129)), 3, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0366 : BasePool := (.node gPool2p23_pool23_part_0364
    gPool2p23_pool23_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0367 : BasePool := (.leaf ⟨((-1705, 5560, -760),
    (-5176, -1865, -2032), (-2168, 80, 5449)), 3, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0368 : BasePool := (.leaf ⟨((3383, -3944, 2720), (4456,
    1367, -3560), (1760, 4120, 3785)), 3, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0369 : BasePool := (.node gPool2p23_pool23_part_0367
    gPool2p23_pool23_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0370 : BasePool := (.node gPool2p23_pool23_part_0366
    gPool2p23_pool23_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0371 : BasePool := (.leaf ⟨((-5225, 2000,
    -1760), (2608, 4631, -2480), (544, -2992, -5015)), 3, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0372 : BasePool := (.leaf ⟨((-4865, 3200, 700),
    (-2480, -4417, 2956), (2140, 2156, 5017)), 3, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0373 : BasePool := (.node gPool2p23_pool23_part_0371
    gPool2p23_pool23_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0374 : BasePool := (.leaf ⟨((-65, -2860, -5120),
    (-1460, 4967, -2756), (5680, 1244, -767)), 3, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0375 : BasePool := (.leaf ⟨((4735, 80, 3460), (-1760,
    -4993, 2524), (2980, -3076, -4007)), 3, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0376 : BasePool := (.node gPool2p23_pool23_part_0374
    gPool2p23_pool23_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0377 : BasePool := (.node gPool2p23_pool23_part_0373
    gPool2p23_pool23_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0378 : BasePool := (.node gPool2p23_pool23_part_0370
    gPool2p23_pool23_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0379 : BasePool := (.node gPool2p23_pool23_part_0363
    gPool2p23_pool23_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0380 : BasePool := (.node gPool2p23_pool23_part_0348
    gPool2p23_pool23_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0381 : BasePool := (.node gPool2p23_pool23_part_0317
    gPool2p23_pool23_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0382 : BasePool := (.leaf ⟨((2585, -4940, 1820), (4940,
    2977, 1064), (-1820, 1064, 5473)), 3, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0383 : BasePool := (.leaf ⟨((479, -5528, 1900), (-5000,
    -1375, -2740), (3028, -1396, -4825)), 4, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0384 : BasePool := (.node gPool2p23_pool23_part_0382
    gPool2p23_pool23_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0385 : BasePool := (.leaf ⟨((-4199, -532, -4060), (2380,
    4415, -3040), (3332, -3824, -2945)), 4, 1, 17,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0386 : BasePool := (.leaf ⟨((1921, 128, 5540), (1360,
    -5695,
    -340), (5372, 1396, -1895)), 4, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0387 : BasePool := (.node gPool2p23_pool23_part_0385
    gPool2p23_pool23_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0388 : BasePool := (.node gPool2p23_pool23_part_0384
    gPool2p23_pool23_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0389 : BasePool := (.leaf ⟨((-4631, 2000, -2992), (-2608,
    -5225, 544), (-2480, 1760, 5015)), 4, 3,
    1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0390 : BasePool := (.leaf ⟨((-5833, 280, 544), (-280,
    3415,
    -4760), (-544, -4760, -3383)), 4, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0391 : BasePool := (.node gPool2p23_pool23_part_0389
    gPool2p23_pool23_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0392 : BasePool := (.leaf ⟨((1375, -2740, 5000), (-1396,
    4825, 3028), (-5528, -1900, 479)), 4, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0393 : BasePool := (.leaf ⟨((1855, -4660, -3040), (916,
    -2905, 5012), (-5488, -2060, -191)), 4, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0394 : BasePool := (.node gPool2p23_pool23_part_0392
    gPool2p23_pool23_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0395 : BasePool := (.node gPool2p23_pool23_part_0391
    gPool2p23_pool23_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0396 : BasePool := (.node gPool2p23_pool23_part_0388
    gPool2p23_pool23_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0397 : BasePool := (.leaf ⟨((5863, -100, 116), (100,
    -865,
    -5800), (116, 5800, -863)), 4, 3,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0398 : BasePool := (.leaf ⟨((3895, 704, 4328), (-2560,
    5065,
    1480), (-3560, -2872, 3671)), 4, 6, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0399 : BasePool := (.node gPool2p23_pool23_part_0397
    gPool2p23_pool23_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0400 : BasePool := (.leaf ⟨((1705, -2728, 4904), (-4840,
    1879, 2728), (-2840, -4840, -1705)), 4, 6,
    6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0401 : BasePool := (.leaf ⟨((-2585, 3860, -3580), (-5260,
    -1727, 1936), (220, 4064, 4223)), 4, 6, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0402 : BasePool := (.node gPool2p23_pool23_part_0400
    gPool2p23_pool23_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0403 : BasePool := (.node gPool2p23_pool23_part_0399
    gPool2p23_pool23_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0404 : BasePool := (.leaf ⟨((-765, 1530, 5610), (4590,
    -3315, 1530), (3570, 4590, -765)), 0,
    0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0405 : BasePool := (.leaf ⟨((1955, -1610, -5290), (3910,
    -3565, 2530), (-3910, -4370, -115)), 3, 0,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0406 : BasePool := (.node gPool2p23_pool23_part_0404
    gPool2p23_pool23_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0407 : BasePool := (.leaf ⟨((4505, 340, -3740), (1972,
    -5185, 1904), (-3196, -2720, -4097)), 4,
    3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0408 : BasePool := (.leaf ⟨((-935, -5644, 1292), (-5780,
    833, -544), (340, -1360, -5695)), 4, 6, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0409 : BasePool := (.node gPool2p23_pool23_part_0407
    gPool2p23_pool23_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0410 : BasePool := (.node gPool2p23_pool23_part_0406
    gPool2p23_pool23_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0411 : BasePool := (.node gPool2p23_pool23_part_0403
    gPool2p23_pool23_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0412 : BasePool := (.node gPool2p23_pool23_part_0396
    gPool2p23_pool23_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0413 : BasePool := (.leaf ⟨((-3315, -1530, 4590), (-4770,
    1965, -2790),
    (-810, -5310, -2355)), 0, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0414 : BasePool := (.leaf ⟨((865, 4700, -3400), (100,
    3425,
    4760), (5800,
    -760, 425)), 4, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0415 : BasePool := (.node gPool2p23_pool23_part_0413
    gPool2p23_pool23_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0416 : BasePool := (.leaf ⟨((2135, -4760, 2680), (5320,
    2465, 140), (-1240,
    2380, 5215)), 4, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0417 : BasePool := (.leaf ⟨((-1225, -3200, -4760),
    (-5600,
    -385, 1700), (-1240, 4900,
    -2975)), 4, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0418 : BasePool := (.node gPool2p23_pool23_part_0416
    gPool2p23_pool23_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0419 : BasePool := (.node gPool2p23_pool23_part_0415
    gPool2p23_pool23_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0420 : BasePool := (.leaf ⟨((-723, 5670, 1314), (5814,
    765,
    -102), (-270,
    1290, -5715)), 0, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0421 : BasePool := (.leaf ⟨((2975, -3740, 3400), (1700,
    -2975, -4760), (4760, 3400,
    -425)), 4, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0422 : BasePool := (.node gPool2p23_pool23_part_0420
    gPool2p23_pool23_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0423 : BasePool := (.leaf ⟨((-1965, -5310, 1530), (2142,
    765, 5406), (-5094, 2370,
    1683)), 0, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0424 : BasePool := (.leaf ⟨((-1965, 5310, -1530), (-2142,
    765, 5406), (5094, 2370, 1683)),
    0, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0425 : BasePool := (.node gPool2p23_pool23_part_0423
    gPool2p23_pool23_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0426 : BasePool := (.node gPool2p23_pool23_part_0422
    gPool2p23_pool23_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0427 : BasePool := (.node gPool2p23_pool23_part_0419
    gPool2p23_pool23_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0428 : BasePool := (.leaf ⟨((-1059, -1530, 5562), (-5670,
    -765, -1290),
    (1062, -5610, -1341)), 0, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0429 : BasePool := (.leaf ⟨((2403, 5346, 210), (-5310,
    2355,
    810), (654,
    -522, 5805)), 0, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0430 : BasePool := (.node gPool2p23_pool23_part_0428
    gPool2p23_pool23_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0431 : BasePool := (.leaf ⟨((3145, -4760, -1360), (-2072,
    -2729, 4760),
    (-4496, -2072, -3145)), 2, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0432 : BasePool := (.leaf ⟨((-2975, -476, -5032), (3740,
    -4135, -1820),
    (-3400, -4132, 2401)), 2, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0433 : BasePool := (.node gPool2p23_pool23_part_0431
    gPool2p23_pool23_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0434 : BasePool := (.node gPool2p23_pool23_part_0430
    gPool2p23_pool23_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0435 : BasePool := (.leaf ⟨((-1055, 3560, 4540), (5464,
    -865, 1948), (1852, 4580, -3161)), 3, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0436 : BasePool := (.leaf ⟨((-2023, 2380, 4964), (3820,
    4415,
    -560), (-3964, 3040, -3073)), 3, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0437 : BasePool := (.node gPool2p23_pool23_part_0435
    gPool2p23_pool23_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0438 : BasePool := (.leaf ⟨((-1921, 1360, -5372), (-4672,
    -3455, 796), (-2980, 4540, 2215)), 4, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0439 : BasePool := (.leaf ⟨((-1631, -5560, 908), (392,
    -1055,
    -5756), (5620, -1540, 665)), 4, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0440 : BasePool := (.node gPool2p23_pool23_part_0438
    gPool2p23_pool23_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0441 : BasePool := (.node gPool2p23_pool23_part_0437
    gPool2p23_pool23_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0442 : BasePool := (.node gPool2p23_pool23_part_0434
    gPool2p23_pool23_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0443 : BasePool := (.node gPool2p23_pool23_part_0427
    gPool2p23_pool23_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0444 : BasePool := (.node gPool2p23_pool23_part_0412
    gPool2p23_pool23_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0445 : BasePool := (.leaf ⟨((-3425, -100, 4760), (2212,
    5159, 1700), (-4216, 2788, -2975)), 4, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0446 : BasePool := (.leaf ⟨((3383, -3944, -2720), (4456,
    1367, 3560), (-1760, -4120, 3785)), 4, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0447 : BasePool := (.node gPool2p23_pool23_part_0445
    gPool2p23_pool23_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0448 : BasePool := (.leaf ⟨((765, 1530, 5610), (-102,
    5661,
    -1530), (-5814, 102, 765)), 0, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0449 : BasePool := (.leaf ⟨((1955,
    1610, 5290), (-782, 5635, -1426), (-5474, -230, 2093)), 2, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0450 : BasePool := (.node gPool2p23_pool23_part_0448
    gPool2p23_pool23_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0451 : BasePool := (.node gPool2p23_pool23_part_0447
    gPool2p23_pool23_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0452 : BasePool := (.leaf ⟨((425, -1768, -5576), (4760,
    -3145, 1360), (-3400, -4624, 1207)), 2, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0453 : BasePool := (.leaf ⟨((4505, -2516, 2788), (340,
    -4063, -4216), (3740, 3400, -2975)), 4, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0454 : BasePool := (.node gPool2p23_pool23_part_0452
    gPool2p23_pool23_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0455 : BasePool := (.leaf ⟨((1683, 1530, 5406), (-5610,
    765,
    1530), (-306, -5610, 1683)), 0, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0456 : BasePool := (.leaf ⟨((-4163,
    1334, 3910), (2530, -3565, 3910), (3266, 4462, 1955)), 3, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0457 : BasePool := (.node gPool2p23_pool23_part_0455
    gPool2p23_pool23_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0458 : BasePool := (.node gPool2p23_pool23_part_0454
    gPool2p23_pool23_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0459 : BasePool := (.node gPool2p23_pool23_part_0451
    gPool2p23_pool23_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0460 : BasePool := (.leaf ⟨((-833, -544, 5780), (1360,
    -5695, -340), (5644, 1292, 935)), 4, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0461 : BasePool := (.leaf ⟨((-2585, -3580, 3860), (-4340,
    -985, -3820), (2980, -4540, -2215)), 4, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0462 : BasePool := (.node gPool2p23_pool23_part_0460
    gPool2p23_pool23_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0463 : BasePool := (.leaf ⟨((765, -3570, -4590), (5730,
    1251, -18), (990, -4482, 3651)), 0, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0464 : BasePool := (.leaf ⟨((2839, 2720, -4352), (-2720,
    5015, 1360), (4352, 1360, 3689)), 3, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0465 : BasePool := (.node gPool2p23_pool23_part_0463
    gPool2p23_pool23_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0466 : BasePool := (.node gPool2p23_pool23_part_0462
    gPool2p23_pool23_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0467 : BasePool := (.leaf ⟨((-5185, 1580, -2240), (-340,
    4385, 3880), (2720, 3560, -3785)), 2, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0468 : BasePool := (.leaf ⟨((4825, -1900, 2740), (700,
    -4135, -4100), (3260, 3700, -3175)), 3, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0469 : BasePool := (.node gPool2p23_pool23_part_0467
    gPool2p23_pool23_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0470 : BasePool := (.leaf ⟨((3425, 100, -4760), (4700,
    865,
    3400), (760, -5800, 425)), 4, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0471 : BasePool := (.leaf ⟨((1683, 1530, -5406), (-5094,
    -1965, -2142), (-2370, 5310, 765)), 0, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0472 : BasePool := (.node gPool2p23_pool23_part_0470
    gPool2p23_pool23_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0473 : BasePool := (.node gPool2p23_pool23_part_0469
    gPool2p23_pool23_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0474 : BasePool := (.node gPool2p23_pool23_part_0466
    gPool2p23_pool23_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0475 : BasePool := (.node gPool2p23_pool23_part_0459
    gPool2p23_pool23_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0476 : BasePool := (.leaf ⟨((2135, -2680, -4760), (-5000,
    -3017, -544), (-2200, 4256,
    -3383)), 2, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0477 : BasePool := (.leaf ⟨((511, -2560, -5252), (5552,
    1855, -364), (1820, -4940, 2585)),
    3, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0478 : BasePool := (.node gPool2p23_pool23_part_0476
    gPool2p23_pool23_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0479 : BasePool := (.leaf ⟨((-5633, -544, -1540), (1456,
    833, -5620), (740, -5780, -665)),
    4, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0480 : BasePool := (.leaf ⟨((665, -740, -5780), (1540,
    5633,
    -544), (5620, -1456, 833)), 4, 6, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0481 : BasePool := (.node gPool2p23_pool23_part_0479
    gPool2p23_pool23_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0482 : BasePool := (.node gPool2p23_pool23_part_0478
    gPool2p23_pool23_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0483 : BasePool := (.leaf ⟨((1449, -4968, 2760), (2760,
    3105, 4140), (-4968, 276, 3105)), 0,
    1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0484 : BasePool := (.leaf ⟨((-1155, -3690, 4410), (1710,
    -4515, -3330), (5490, 630, 1965)), 0, 0, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0485 : BasePool := (.node gPool2p23_pool23_part_0483
    gPool2p23_pool23_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0486 : BasePool := (.leaf ⟨((-1155, -3690, -4410), (1710,
    -4515, 3330), (-5490, -630, 1965)), 0, 0,
    13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0487 : BasePool := (.leaf ⟨((45, 5310, 2490), (5610,
    -765,
    1530), (1710, 2370, -5085)), 0, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0488 : BasePool := (.node gPool2p23_pool23_part_0486
    gPool2p23_pool23_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0489 : BasePool := (.node gPool2p23_pool23_part_0485
    gPool2p23_pool23_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0490 : BasePool := (.node gPool2p23_pool23_part_0482
    gPool2p23_pool23_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0491 : BasePool := (.leaf ⟨((-1055, -4840, -3140),
    (-5560,
    1705, -760), (1540, 2840,
    -4895)), 3, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0492 : BasePool := (.leaf ⟨((-3815, 4180, -1540), (1540,
    -665, -5620), (-4180, -4060,
    -665)), 2, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0493 : BasePool := (.node gPool2p23_pool23_part_0491
    gPool2p23_pool23_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0494 : BasePool := (.leaf ⟨((-3645, 210, 4590), (-1614,
    5427, -1530), (-4302,
    -2214, -3315)), 0, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0495 : BasePool := (.leaf ⟨((-1055, 4540, 3560), (3260,
    3455, -3440), (-4760, 1360,
    -3145)), 2, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0496 : BasePool := (.node gPool2p23_pool23_part_0494
    gPool2p23_pool23_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0497 : BasePool := (.node gPool2p23_pool23_part_0493
    gPool2p23_pool23_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0498 : BasePool := (.leaf ⟨((665, -740, 5780), (-5420,
    -2215, 340), (2140,
    -5380, -935)), 3, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0499 : BasePool := (.leaf ⟨((4865, 1360, 2980), (2480,
    -5015, -1760), (2140, 2720,
    -4735)), 4, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0500 : BasePool := (.node gPool2p23_pool23_part_0498
    gPool2p23_pool23_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0501 : BasePool := (.leaf ⟨((-95, -4660, 3560), (4940,
    1855,
    2560), (-3160, 3040,
    3895)), 4, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0502 : BasePool := (.leaf ⟨((-1485, 3570, 4410), (-3234,
    3213, -3690), (-4662, -3366,
    1155)), 0, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0503 : BasePool := (.node gPool2p23_pool23_part_0501
    gPool2p23_pool23_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0504 : BasePool := (.node gPool2p23_pool23_part_0500
    gPool2p23_pool23_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0505 : BasePool := (.node gPool2p23_pool23_part_0497
    gPool2p23_pool23_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0506 : BasePool := (.node gPool2p23_pool23_part_0490
    gPool2p23_pool23_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0507 : BasePool := (.node gPool2p23_pool23_part_0475
    gPool2p23_pool23_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0508 : BasePool := (.node gPool2p23_pool23_part_0444
    gPool2p23_pool23_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0509 : BasePool := (.node gPool2p23_pool23_part_0381
    gPool2p23_pool23_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p23_pool23_part_0510 : BasePool := (.node gPool2p23_pool23_part_0254
    gPool2p23_pool23_part_0509)

/-- Generated certificate root. -/
noncomputable def pool23 : BasePool := gPool2p23_pool23_part_0510

theorem pool23_ok : poolValid 17 23 dirs17 dirs23 pool23 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
