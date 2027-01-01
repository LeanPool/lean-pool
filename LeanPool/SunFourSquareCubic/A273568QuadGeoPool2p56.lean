/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p56 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool56` for the quad geo pool2p56 case. -/
noncomputable abbrev gPool2p56_pool56_part_0000 : BasePool := (.leaf ⟨((-4417, 2956, 2480), (-2156,
    -5017, 2140), (3200, 700, 4865)), 3, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0001 : BasePool := (.leaf ⟨((2329, 2380, 4828), (2828,
    3935,
    -3304), (-4580, 3640, 415)), 1, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0002 : BasePool := (.node gPool2p56_pool56_part_0000
    gPool2p56_pool56_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0003 : BasePool := (.leaf ⟨((-4225, 740, 4000), (3524,
    -2215,
    4132), (2032, 5380, 1151)), 2, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0004 : BasePool := (.leaf ⟨((-865, -5800, 100), (5800,
    -863,
    116),
    (-100, 116, 5863)), 2, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0005 : BasePool := (.node gPool2p56_pool56_part_0003
    gPool2p56_pool56_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0006 : BasePool := (.node gPool2p56_pool56_part_0002
    gPool2p56_pool56_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0007 : BasePool := (.leaf ⟨((-1753, 796, 5540), (5596,
    353,
    1720), (-100, 5800, -865)), 3, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0008 : BasePool := (.leaf ⟨((5085, -870, 2790), (-2490,
    -4221, 3222),
    (1530, -3978, -4029)), 0, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0009 : BasePool := (.node gPool2p56_pool56_part_0007
    gPool2p56_pool56_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0010 : BasePool := (.leaf ⟨((2977, -1064, -4940), (1064,
    -5473,
    1820), (-4940, -1820, -2585)), 1, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0011 : BasePool := (.leaf ⟨((3383, 2720, 3944), (-2720,
    5065,
    -1160), (-3944, -1160, 4183)), 1, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0012 : BasePool := (.node gPool2p56_pool56_part_0010
    gPool2p56_pool56_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0013 : BasePool := (.node gPool2p56_pool56_part_0009
    gPool2p56_pool56_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0014 : BasePool := (.node gPool2p56_pool56_part_0006
    gPool2p56_pool56_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0015 : BasePool := (.leaf ⟨((-1631, 5620,
    -392), (-908, -665, -5756), (-5560, -1540, 1055)), 1, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0016 : BasePool := (.leaf ⟨((-4385, -2600,
    -2900), (3560, -4447, -1396), (-1580, -2804, 4903)), 1, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0017 : BasePool := (.node gPool2p56_pool56_part_0015
    gPool2p56_pool56_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0018 : BasePool := (.leaf ⟨((4777,
    136, -3400), (3064, 2377, 4400), (1480, -5360, 1865)), 2, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0019 : BasePool := (.leaf ⟨((935, -340,
    -5780), (3796, -4385, 872), (-4372, -3880, -479)), 2, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0020 : BasePool := (.node gPool2p56_pool56_part_0018
    gPool2p56_pool56_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0021 : BasePool := (.node gPool2p56_pool56_part_0017
    gPool2p56_pool56_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0022 : BasePool := (.leaf ⟨((95,
    5644, 1592), (-4940, 935, -3020), (-3160, -1292, 4769)), 3, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0023 : BasePool := (.leaf ⟨((4735, 3440,
    -380), (2720, -4097, -3196), (-2140, 2404, -4903)), 3, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0024 : BasePool := (.node gPool2p56_pool56_part_0022
    gPool2p56_pool56_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0025 : BasePool := (.leaf ⟨((5665, 980,
    -1160), (980, 1063, 5684), (1160, -5684, 863)), 3, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0026 : BasePool := (.leaf ⟨((415, 4828, 3304),
    (-4580, 2329, -2828), (-3640, -2380, 3935)), 1, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0027 : BasePool := (.node gPool2p56_pool56_part_0025
    gPool2p56_pool56_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0028 : BasePool := (.node gPool2p56_pool56_part_0024
    gPool2p56_pool56_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0029 : BasePool := (.node gPool2p56_pool56_part_0021
    gPool2p56_pool56_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0030 : BasePool := (.node gPool2p56_pool56_part_0014
    gPool2p56_pool56_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0031 : BasePool := (.leaf ⟨((-5833, 280, -544), (-280,
    3415,
    4760), (544, 4760, -3383)), 3, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0032 : BasePool := (.leaf ⟨((1921, 2720, 4828), (1328,
    4735,
    -3196), (-5380, 2140, 935)), 3, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0033 : BasePool := (.node gPool2p56_pool56_part_0031
    gPool2p56_pool56_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0034 : BasePool := (.leaf ⟨((1367, -3560, -4456), (4120,
    3785, -1760), (3944, -2720, 3383)), 3, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0035 : BasePool := (.leaf ⟨((-3647, -3904, -2420), (1904,
    -4097, 3740), (-4180, 1540, 3815)), 3, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0036 : BasePool := (.node gPool2p56_pool56_part_0034
    gPool2p56_pool56_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0037 : BasePool := (.node gPool2p56_pool56_part_0033
    gPool2p56_pool56_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0038 : BasePool := (.leaf ⟨((-2615, 4960, 1720), (5120,
    1985, 2060), (1160, 2420, -5215)), 1, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0039 : BasePool := (.leaf ⟨((457, -2720, 5176), (1760,
    5015,
    2480), (-5576, 1360, 1207)), 1, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0040 : BasePool := (.node gPool2p56_pool56_part_0038
    gPool2p56_pool56_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0041 : BasePool := (.leaf ⟨((5287, 340, -2516), (-1900,
    4385, -3400), (1684, 3880, 4063)), 1, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0042 : BasePool := (.leaf ⟨((5215, -2420, -1160), (-2612,
    -5159, -980), (-616, 1388, -5665)), 1, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0043 : BasePool := (.node gPool2p56_pool56_part_0041
    gPool2p56_pool56_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0044 : BasePool := (.node gPool2p56_pool56_part_0040
    gPool2p56_pool56_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0045 : BasePool := (.node gPool2p56_pool56_part_0037
    gPool2p56_pool56_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0046 : BasePool := (.leaf ⟨((-5405, -2254, 322), (-1610,
    3197, -4646), (1610, -4370, -3565)), 3, 6,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0047 : BasePool := (.leaf ⟨((-1207, -1360, 5576), (4624,
    3145, 1768), (-3400, 4760, 425)), 1, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0048 : BasePool := (.node gPool2p56_pool56_part_0046
    gPool2p56_pool56_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0049 : BasePool := (.leaf ⟨((-5015, 80, -3040), (1360,
    -5185, -2380), (-2720, -2740, 4415)), 4, 0, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0050 : BasePool := (.leaf ⟨((4639, 952, 3460), (-3400,
    2975,
    3740), (-1148, -4964, 2905)), 1, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0051 : BasePool := (.node gPool2p56_pool56_part_0049
    gPool2p56_pool56_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0052 : BasePool := (.node gPool2p56_pool56_part_0048
    gPool2p56_pool56_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0053 : BasePool := (.leaf ⟨((4967, 2756, 1460), (1244,
    767,
    -5680), (-2860, 5120, 65)), 1, 1, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0054 : BasePool := (.leaf ⟨((-5185, 2720, -340), (-2608,
    -5119, -1180), (-844, -892, 5735)), 1, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0055 : BasePool := (.node gPool2p56_pool56_part_0053
    gPool2p56_pool56_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0056 : BasePool := (.leaf ⟨((4033, -4256, -140), (4144,
    3967, -1220), (980, 740, 5735)), 1, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0057 : BasePool := (.leaf ⟨((-3839, 4420, 352), (548,
    935,
    -5764), (-4400, -3740, -1025)), 1, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0058 : BasePool := (.node gPool2p56_pool56_part_0056
    gPool2p56_pool56_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0059 : BasePool := (.node gPool2p56_pool56_part_0055
    gPool2p56_pool56_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0060 : BasePool := (.node gPool2p56_pool56_part_0052
    gPool2p56_pool56_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0061 : BasePool := (.node gPool2p56_pool56_part_0045
    gPool2p56_pool56_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0062 : BasePool := (.node gPool2p56_pool56_part_0030
    gPool2p56_pool56_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0063 : BasePool := (.leaf ⟨((3175, 2740, -4100), (1004,
    4415, 3728), (4828,
    -2720, 1921)), 1, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0064 : BasePool := (.leaf ⟨((193, -5024, -3020), (976,
    3007,
    -4940), (5780, -340,
    935)), 1, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0065 : BasePool := (.node gPool2p56_pool56_part_0063
    gPool2p56_pool56_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0066 : BasePool := (.leaf ⟨((2975, -4216, -2788), (1240,
    3745, -4340), (4900, 1612,
    2791)), 1, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0067 : BasePool := (.leaf ⟨((5705, 1112, -784), (40,
    3241,
    4888), (1360, -4760, 3145)), 1,
    5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0068 : BasePool := (.node gPool2p56_pool56_part_0066
    gPool2p56_pool56_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0069 : BasePool := (.node gPool2p56_pool56_part_0065
    gPool2p56_pool56_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0070 : BasePool := (.leaf ⟨((-4505, -3644, -908), (3740,
    -4225, -1600), (340, -1808,
    5569)), 1, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0071 : BasePool := (.leaf ⟨((-5351, 1900, -1468), (-2068,
    -1825, 5176), (1220, 5240,
    2335)), 2, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0072 : BasePool := (.node gPool2p56_pool56_part_0070
    gPool2p56_pool56_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0073 : BasePool := (.leaf ⟨((-5185, 1088, -2516), (-2320,
    -4609, 2788), (-1460,
    3460, 4505)), 2, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0074 : BasePool := (.leaf ⟨((-415, -3640, -4580), (-5560,
    -1183, 1444), (-1820, 4444,
    -3367)), 2, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0075 : BasePool := (.node gPool2p56_pool56_part_0073
    gPool2p56_pool56_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0076 : BasePool := (.node gPool2p56_pool56_part_0072
    gPool2p56_pool56_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0077 : BasePool := (.node gPool2p56_pool56_part_0069
    gPool2p56_pool56_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0078 : BasePool := (.leaf ⟨((-1865, 1480, 5360), (3400,
    4777,
    -136), (-4400, 3064, -2377)), 2, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0079 : BasePool := (.leaf ⟨((-5065, -2560, 1480), (2560,
    -2327,
    4736), (-1480, 4736, 3127)), 2, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0080 : BasePool := (.node gPool2p56_pool56_part_0078
    gPool2p56_pool56_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0081 : BasePool := (.leaf ⟨((-4385, -2900, 2600), (3860,
    -2713, 3484), (-520, 4316, 3937)), 2, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0082 : BasePool := (.leaf ⟨((5159, -1388, 2420), (980,
    5665,
    1160), (-2612, -616, 5215)), 3, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0083 : BasePool := (.node gPool2p56_pool56_part_0081
    gPool2p56_pool56_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0084 : BasePool := (.node gPool2p56_pool56_part_0080
    gPool2p56_pool56_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0085 : BasePool := (.leaf ⟨((3239, 3052, -3820),
    (4340, -3905, 560), (-2252, -3136, -4415)), 3, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0086 : BasePool := (.leaf ⟨((-2663, -3460, 3916),
    (3260, 2335, 4280), (-4084, 4120, 863)), 3, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0087 : BasePool := (.node gPool2p56_pool56_part_0085
    gPool2p56_pool56_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0088 : BasePool := (.leaf ⟨((-5537, -1720, -884),
    (1240, -5215, 2380), (-1484, 2060, 5287)), 3, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0089 : BasePool := (.leaf ⟨((5287, -340, -2516), (1900,
    4385, 3400), (1684, -3880, 4063)), 3, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0090 : BasePool := (.node gPool2p56_pool56_part_0088
    gPool2p56_pool56_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0091 : BasePool := (.node gPool2p56_pool56_part_0087
    gPool2p56_pool56_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0092 : BasePool := (.node gPool2p56_pool56_part_0084
    gPool2p56_pool56_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0093 : BasePool := (.node gPool2p56_pool56_part_0077
    gPool2p56_pool56_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0094 : BasePool := (.leaf ⟨((-3073, -560, 4964), (-3040,
    -4415, -2380), (3964, -3820, 2023)), 3, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0095 : BasePool := (.leaf ⟨((-3713, -16, 4540), (-4384,
    1537, -3580), (-1180, -5660, -985)), 3, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0096 : BasePool := (.node gPool2p56_pool56_part_0094
    gPool2p56_pool56_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0097 : BasePool := (.leaf ⟨((-289, 3052, 5000), (5780,
    -665,
    740), (952, 4964, -2975)), 3, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0098 : BasePool := (.leaf ⟨((-4097, 4196, -80), (3196,
    3047,
    -3860), (-2720, -2740, -4415)), 3, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0099 : BasePool := (.node gPool2p56_pool56_part_0097
    gPool2p56_pool56_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0100 : BasePool := (.node gPool2p56_pool56_part_0096
    gPool2p56_pool56_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0101 : BasePool := (.leaf ⟨((-5225, -2656, 208), (1760,
    -3785, -4120), (2000, -3608, 4169)), 3, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0102 : BasePool := (.leaf ⟨((3415, -2632, 3976), (3080,
    4951, 632), (-3640, 1720, 4265)), 3, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0103 : BasePool := (.node gPool2p56_pool56_part_0101
    gPool2p56_pool56_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0104 : BasePool := (.leaf ⟨((-665, 740, 5780), (-4964,
    2975,
    -952), (-3052, -5000, 289)), 4, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0105 : BasePool := (.leaf ⟨((2215, -4540, -2980), (796,
    3455, -4672), (5372, 1360, 1921)), 4, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0106 : BasePool := (.node gPool2p56_pool56_part_0104
    gPool2p56_pool56_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0107 : BasePool := (.node gPool2p56_pool56_part_0103
    gPool2p56_pool56_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0108 : BasePool := (.node gPool2p56_pool56_part_0100
    gPool2p56_pool56_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0109 : BasePool := (.leaf ⟨((3937, -1180, 4184), (1060,
    5735, 620), (-4216, 340, 4063)), 4, 3, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0110 : BasePool := (.leaf ⟨((-3671, -1480, 4328), (2872,
    -5065, 704), (3560, 2560, 3895)), 4, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0111 : BasePool := (.node gPool2p56_pool56_part_0109
    gPool2p56_pool56_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0112 : BasePool := (.leaf ⟨((-5849, -268, -340), (-340,
    5695, 1360), (268, 1376, -5695)), 4, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0113 : BasePool := (.leaf ⟨((-4505, 3740, -340), (-3748,
    -4511, 40), (-236, 248, 5855)), 4, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0114 : BasePool := (.node gPool2p56_pool56_part_0112
    gPool2p56_pool56_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0115 : BasePool := (.node gPool2p56_pool56_part_0111
    gPool2p56_pool56_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0116 : BasePool := (.leaf ⟨((2615, 1600, -5000), (320,
    5527,
    1936), (5240, -1136, 2377)), 4, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0117 : BasePool := (.leaf ⟨((935, -4940, -3020), (-340,
    3007, -5024), (5780, 976, 193)), 4, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0118 : BasePool := (.node gPool2p56_pool56_part_0116
    gPool2p56_pool56_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0119 : BasePool := (.leaf ⟨((2975, 4216, -2788), (3400,
    -4063, -2516), (-3740, -340, -4505)), 3, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0120 : BasePool := (.leaf ⟨((-5085, 2790, -870), (1962,
    1965, -5166), (-2166, -4770, -2637)), 0, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0121 : BasePool := (.node gPool2p56_pool56_part_0119
    gPool2p56_pool56_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0122 : BasePool := (.node gPool2p56_pool56_part_0118
    gPool2p56_pool56_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0123 : BasePool := (.node gPool2p56_pool56_part_0115
    gPool2p56_pool56_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0124 : BasePool := (.node gPool2p56_pool56_part_0108
    gPool2p56_pool56_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0125 : BasePool := (.node gPool2p56_pool56_part_0093
    gPool2p56_pool56_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0126 : BasePool := (.node gPool2p56_pool56_part_0062
    gPool2p56_pool56_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0127 : BasePool := (.leaf ⟨((-2403, 2646, 4650), (-2250,
    4125, -3510),
    (-4854, -3222, -675)), 0, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0128 : BasePool := (.leaf ⟨((-4417, -2956, 2480), (2156,
    -5017, -2140),
    (3200, -700, 4865)), 1, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0129 : BasePool := (.node gPool2p56_pool56_part_0127
    gPool2p56_pool56_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0130 : BasePool := (.leaf ⟨((4223, 3836, -1360), (-3164,
    4327, 2380),
    (2560, -980, 5185)), 1, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0131 : BasePool := (.leaf ⟨((1319, 3308, -4660), (-1580,
    -4385, -3560),
    (-5492, 2056, -95)), 1, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0132 : BasePool := (.node gPool2p56_pool56_part_0130
    gPool2p56_pool56_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0133 : BasePool := (.node gPool2p56_pool56_part_0129
    gPool2p56_pool56_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0134 : BasePool := (.leaf ⟨((5375, -2212, -784), (700,
    -359,
    5812), (-2240, -5420, -65)), 1, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0135 : BasePool := (.leaf ⟨((-1631, 4492, -3400), (-4340,
    1255, 3740),
    (3592, 3556, 2975)), 2, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0136 : BasePool := (.node gPool2p56_pool56_part_0134
    gPool2p56_pool56_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0137 : BasePool := (.leaf ⟨((2335, -4328, -3196), (-4120,
    -3679, 1972),
    (-3460, 1460, -4505)), 2, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0138 : BasePool := (.leaf ⟨((-4135, -2860, -3020), (1900,
    -5087, 2216),
    (-3700, 584, 4513)), 2, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0139 : BasePool := (.node gPool2p56_pool56_part_0137
    gPool2p56_pool56_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0140 : BasePool := (.node gPool2p56_pool56_part_0136
    gPool2p56_pool56_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0141 : BasePool := (.node gPool2p56_pool56_part_0133
    gPool2p56_pool56_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0142 : BasePool := (.leaf ⟨((-4895, 2840, 1540),
    (2968, 2849, 4180), (1276, 4268, -3815)), 3, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0143 : BasePool := (.leaf ⟨((-4249, 2380, -3268), (2732,
    5185, 224), (2980, -1360, -4865)), 3, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0144 : BasePool := (.node gPool2p56_pool56_part_0142
    gPool2p56_pool56_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0145 : BasePool := (.leaf ⟨((-5351, -1900, 1468), (2068,
    -1825, 5176), (-1220, 5240, 2335)), 3, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0146 : BasePool := (.leaf ⟨((-4697, -3004, -1820), (-604,
    -2303, 5360), (-3460, 4480, 1535)), 3, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0147 : BasePool := (.node gPool2p56_pool56_part_0145
    gPool2p56_pool56_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0148 : BasePool := (.node gPool2p56_pool56_part_0144
    gPool2p56_pool56_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0149 : BasePool := (.leaf ⟨((4895, 1540,
    2840), (-2492, 5081, 1540), (-2056, -2492, 4895)), 3, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0150 : BasePool := (.leaf ⟨((-2329, 4372,
    3140), (-340, 3295, -4840), (-5372, -2104, -1055)), 3, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0151 : BasePool := (.node gPool2p56_pool56_part_0149
    gPool2p56_pool56_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0152 : BasePool := (.leaf ⟨((-767,
    2756, 5120), (1244, -4967, 2860), (5680, 1460, 65)), 4, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0153 : BasePool := (.leaf ⟨((-2335, 3460,
    4120), (3260, -2663, 4084), (4280, 3916, -863)), 4, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0154 : BasePool := (.node gPool2p56_pool56_part_0152
    gPool2p56_pool56_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0155 : BasePool := (.node gPool2p56_pool56_part_0151
    gPool2p56_pool56_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0156 : BasePool := (.node gPool2p56_pool56_part_0148
    gPool2p56_pool56_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0157 : BasePool := (.node gPool2p56_pool56_part_0141
    gPool2p56_pool56_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0158 : BasePool := (.leaf ⟨((-935, 5660, 1220), (3740,
    -353,
    4504), (4420, 1496, -3553)), 4, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0159 : BasePool := (.leaf ⟨((3455, 3812, -2816), (-3260,
    4441, 2012), (3440, 380, 4735)), 2, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0160 : BasePool := (.node gPool2p56_pool56_part_0158
    gPool2p56_pool56_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0161 : BasePool := (.leaf ⟨((-5185, 1580, -2240), (2380,
    217, -5356), (-1360, -5644, -833)), 2, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0162 : BasePool := (.leaf ⟨((-487, 2284, -5380), (-5716,
    -1313, -40), (-1220, 5240, 2335)), 3, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0163 : BasePool := (.node gPool2p56_pool56_part_0161
    gPool2p56_pool56_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0164 : BasePool := (.node gPool2p56_pool56_part_0160
    gPool2p56_pool56_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0165 : BasePool := (.leaf ⟨((3935, 4340, -280), (-1484,
    985,
    -5588), (-4088, 3820, 1759)), 1, 3,
    16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0166 : BasePool := (.leaf ⟨((3041, -3580, -3512), (-4988,
    -2585, -1684), (-520, 3860, -4385)), 2, 2, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0167 : BasePool := (.node gPool2p56_pool56_part_0165
    gPool2p56_pool56_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0168 : BasePool := (.leaf ⟨((-1207, 3400, 4624), (-4280,
    2615, -3040), (-3824, -4000, 1943)), 4, 2,
    6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0169 : BasePool := (.leaf ⟨((863, -116, -5800), (116,
    5863,
    -100), (5800, -100, 865)), 3, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0170 : BasePool := (.node gPool2p56_pool56_part_0168
    gPool2p56_pool56_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0171 : BasePool := (.node gPool2p56_pool56_part_0167
    gPool2p56_pool56_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0172 : BasePool := (.node gPool2p56_pool56_part_0164
    gPool2p56_pool56_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0173 : BasePool := (.leaf ⟨((4097, -2404, -3440), (3196,
    4903, 380), (2720, -2140, 4735)),
    2, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0174 : BasePool := (.leaf ⟨((4903, 2140, -2404), (-380,
    4735, 3440), (3196, -2720, 4097)), 2, 3,
    16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0175 : BasePool := (.node gPool2p56_pool56_part_0173
    gPool2p56_pool56_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0176 : BasePool := (.leaf ⟨((-385, 4720, -3460), (-3808,
    2431, 3740), (4444, 2492, 2905)), 3, 1,
    14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0177 : BasePool := (.leaf ⟨((-289, -5780, -952), (-3052,
    -665, 4964), (-5000, 740, -2975)), 3, 2, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0178 : BasePool := (.node gPool2p56_pool56_part_0176
    gPool2p56_pool56_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0179 : BasePool := (.node gPool2p56_pool56_part_0175
    gPool2p56_pool56_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0180 : BasePool := (.leaf ⟨((2355, -4734, 2538), (-4590,
    -3213, -1734), (2790, -1290,
    -4995)), 0, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0181 : BasePool := (.leaf ⟨((5665, 1516, 88), (-340, 935,
    5780), (1480, -5588, 991)), 1,
    5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0182 : BasePool := (.node gPool2p56_pool56_part_0180
    gPool2p56_pool56_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0183 : BasePool := (.leaf ⟨((5695, -1040, -940), (1088,
    5759, 220), (884, -388, 5785)), 2, 1,
    17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0184 : BasePool := (.leaf ⟨((2135, 2680, 4760), (-3512,
    -3241, 3400), (4184, -4088, 425)), 3, 1, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0185 : BasePool := (.node gPool2p56_pool56_part_0183
    gPool2p56_pool56_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0186 : BasePool := (.node gPool2p56_pool56_part_0182
    gPool2p56_pool56_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0187 : BasePool := (.node gPool2p56_pool56_part_0179
    gPool2p56_pool56_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0188 : BasePool := (.node gPool2p56_pool56_part_0172
    gPool2p56_pool56_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0189 : BasePool := (.node gPool2p56_pool56_part_0157
    gPool2p56_pool56_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0190 : BasePool := (.leaf ⟨((-2975, 4964, 952), (-740,
    665,
    -5780),
    (-5000, -3052, 289)), 3, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0191 : BasePool := (.leaf ⟨((2329, -2380, -4828), (-2228,
    -5215, 1496),
    (-4900, 1240, -2975)), 4, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0192 : BasePool := (.node gPool2p56_pool56_part_0190
    gPool2p56_pool56_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0193 : BasePool := (.leaf ⟨((-4057, 2860, 3124), (-2420,
    1985,
    -4960), (-3476, -4720, -193)), 4, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0194 : BasePool := (.leaf ⟨((473, 2740, 5164), (340,
    -5185,
    2720),
    (5836, 80, -577)), 4, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0195 : BasePool := (.node gPool2p56_pool56_part_0193
    gPool2p56_pool56_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0196 : BasePool := (.node gPool2p56_pool56_part_0192
    gPool2p56_pool56_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0197 : BasePool := (.leaf ⟨((-3481, 4540, -1292), (-4708,
    -3455,
    544), (-340, 1360, 5695)), 4, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0198 : BasePool := (.leaf ⟨((1865, -4400, 3400), (-5360,
    -2377, -136),
    (1480, -3064, -4777)), 4, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0199 : BasePool := (.node gPool2p56_pool56_part_0197
    gPool2p56_pool56_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0200 : BasePool := (.leaf ⟨((1855, 5228, 1904), (-4940,
    2471, -1972),
    (-2560, -980, 5185)), 4, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0201 : BasePool := (.leaf ⟨((-2975, -4444, 2408), (-3740,
    3815, 2420),
    (-3400, -308, -4769)), 4, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0202 : BasePool := (.node gPool2p56_pool56_part_0200
    gPool2p56_pool56_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0203 : BasePool := (.node gPool2p56_pool56_part_0199
    gPool2p56_pool56_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0204 : BasePool := (.node gPool2p56_pool56_part_0196
    gPool2p56_pool56_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0205 : BasePool := (.leaf ⟨((4415, 3040, 2380),
    (560, 3073, -4964), (-3820, 3964, 2023)), 4, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0206 : BasePool := (.leaf ⟨((-1705, -4840, 2840), (-3944,
    3145, 2992), (-3992, -1040, -4169)), 1, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0207 : BasePool := (.node gPool2p56_pool56_part_0205
    gPool2p56_pool56_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0208 : BasePool := (.leaf ⟨((1559, -2800, -4912),
    (-5488, -1975, -616), (-1360, 4760, -3145)), 1, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0209 : BasePool := (.leaf ⟨((5863, 100, 116), (-100,
    -865, 5800), (116, -5800, -863)), 2, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0210 : BasePool := (.node gPool2p56_pool56_part_0208
    gPool2p56_pool56_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0211 : BasePool := (.node gPool2p56_pool56_part_0207
    gPool2p56_pool56_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0212 : BasePool := (.leaf ⟨((3127, -4960, 136),
    (-4000, -2615, -3400), (2936, 1720, -4777)), 3, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0213 : BasePool := (.leaf ⟨((5665, -340, 1480), (340,
    -5287, -2516), (1480, 2516, -5087)), 3, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0214 : BasePool := (.node gPool2p56_pool56_part_0212
    gPool2p56_pool56_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0215 : BasePool := (.leaf ⟨((-5735, -1060, 620), (-4,
    -2945, -5072), (1228, -4960, 2879)), 4, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0216 : BasePool := (.leaf ⟨((1943, 2320, -5024), (5360,
    535,
    2320), (1376, -5360, -1943)), 4, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0217 : BasePool := (.node gPool2p56_pool56_part_0215
    gPool2p56_pool56_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0218 : BasePool := (.node gPool2p56_pool56_part_0214
    gPool2p56_pool56_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0219 : BasePool := (.node gPool2p56_pool56_part_0211
    gPool2p56_pool56_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0220 : BasePool := (.node gPool2p56_pool56_part_0204
    gPool2p56_pool56_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0221 : BasePool := (.leaf ⟨((-2975,
    4964, -952), (-740, 665, 5780), (5000, 3052, 289)), 4, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0222 : BasePool := (.leaf ⟨((799, -4760,
    -3332), (5768, 1055, -124), (700, -3260, 4825)), 1, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0223 : BasePool := (.node gPool2p56_pool56_part_0221
    gPool2p56_pool56_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0224 : BasePool := (.leaf ⟨((1369, -5500,
    1508), (-1892, 1025, 5456), (-5380, -1760, -1535)), 4, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0225 : BasePool := (.leaf ⟨((-5849, 268, 340),
    (340, 5695, 1360), (-268, 1376, -5695)), 1, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0226 : BasePool := (.node gPool2p56_pool56_part_0224
    gPool2p56_pool56_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0227 : BasePool := (.node gPool2p56_pool56_part_0223
    gPool2p56_pool56_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0228 : BasePool := (.leaf ⟨((-457, -4576,
    -3640), (-4576, -1993, 3080), (-3640, 3080, -3415)), 1, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0229 : BasePool := (.leaf ⟨((4199, 3332,
    2380), (-1820, -1535, 5360), (3668, -4576, -65)), 2, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0230 : BasePool := (.node gPool2p56_pool56_part_0228
    gPool2p56_pool56_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0231 : BasePool := (.leaf ⟨((-833, 5780,
    -544), (-4340, -985, -3820), (-3856, -140, 4417)), 4, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0232 : BasePool := (.leaf ⟨((-935, -5380, 2140),
    (4420, 737, 3784), (-3740, 2216, 3937)), 3, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0233 : BasePool := (.node gPool2p56_pool56_part_0231
    gPool2p56_pool56_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0234 : BasePool := (.node gPool2p56_pool56_part_0230
    gPool2p56_pool56_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0235 : BasePool := (.node gPool2p56_pool56_part_0227
    gPool2p56_pool56_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0236 : BasePool := (.leaf ⟨((-3415, -3640, 3080), (280,
    -3935, -4340), (4760, -2380, 2465)), 1, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0237 : BasePool := (.leaf ⟨((5185, 2380, 1360), (2732,
    -4249, -2980), (-224, 3268, -4865)), 1, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0238 : BasePool := (.node gPool2p56_pool56_part_0236
    gPool2p56_pool56_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0239 : BasePool := (.leaf ⟨((4825, 700, -3260), (-3332,
    799,
    -4760), (-124, 5768, 1055)), 1, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0240 : BasePool := (.leaf ⟨((3937,
    1180, -4184), (-1060, 5735, 620), (4216, 340, 4063)), 1, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0241 : BasePool := (.node gPool2p56_pool56_part_0239
    gPool2p56_pool56_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0242 : BasePool := (.node gPool2p56_pool56_part_0238
    gPool2p56_pool56_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0243 : BasePool := (.leaf ⟨((-2329, -4900, 2228), (4828,
    -2975, -1496), (2380, 1240, 5215)), 1, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0244 : BasePool := (.leaf ⟨((577, 5164, -2720), (5836,
    -473,
    340), (80, -2740, -5185)), 1, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0245 : BasePool := (.node gPool2p56_pool56_part_0243
    gPool2p56_pool56_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0246 : BasePool := (.leaf ⟨((-2905, -4660, 2060), (-5068,
    2399, -1720), (524, -2632, -5215)), 1, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0247 : BasePool := (.leaf ⟨((-5015, 544, 2992), (-1760,
    -5225, -2000), (2480, -2608, 4631)), 1, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0248 : BasePool := (.node gPool2p56_pool56_part_0246
    gPool2p56_pool56_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0249 : BasePool := (.node gPool2p56_pool56_part_0245
    gPool2p56_pool56_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0250 : BasePool := (.node gPool2p56_pool56_part_0242
    gPool2p56_pool56_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0251 : BasePool := (.node gPool2p56_pool56_part_0235
    gPool2p56_pool56_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0252 : BasePool := (.node gPool2p56_pool56_part_0220
    gPool2p56_pool56_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0253 : BasePool := (.node gPool2p56_pool56_part_0189
    gPool2p56_pool56_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0254 : BasePool := (.node gPool2p56_pool56_part_0126
    gPool2p56_pool56_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0255 : BasePool := (.leaf ⟨((4895, -2968, -1276), (2840,
    2849, 4268),
    (-1540, -4180, 3815)), 1, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0256 : BasePool := (.leaf ⟨((2593, 5224, 620), (5176,
    -2657,
    740), (940, 220,
    -5785)), 2, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0257 : BasePool := (.node gPool2p56_pool56_part_0255
    gPool2p56_pool56_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0258 : BasePool := (.leaf ⟨((439, -80, -5848), (752,
    -5815,
    136), (-5800, -760,
    -425)), 2, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0259 : BasePool := (.leaf ⟨((5665, -980, 1160), (-980,
    1063,
    5684), (-1160, -5684, 863)), 2,
    5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0260 : BasePool := (.node gPool2p56_pool56_part_0258
    gPool2p56_pool56_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0261 : BasePool := (.node gPool2p56_pool56_part_0257
    gPool2p56_pool56_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0262 : BasePool := (.leaf ⟨((-4183, 2056, 3560), (3656,
    4183, 1880), (-1880, 3560,
    -4265)), 3, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0263 : BasePool := (.leaf ⟨((-4993, 1276, -2800), (-476,
    -5593, -1700), (-3040, -1220,
    4865)), 3, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0264 : BasePool := (.node gPool2p56_pool56_part_0262
    gPool2p56_pool56_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0265 : BasePool := (.leaf ⟨((4033, 4256, -140), (-4144,
    3967, 1220), (980, -740,
    5735)), 3, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0266 : BasePool := (.leaf ⟨((3415, 4760, 280), (-4760,
    3383,
    544), (280, -544, 5833)), 3,
    5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0267 : BasePool := (.node gPool2p56_pool56_part_0265
    gPool2p56_pool56_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0268 : BasePool := (.node gPool2p56_pool56_part_0264
    gPool2p56_pool56_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0269 : BasePool := (.node gPool2p56_pool56_part_0261
    gPool2p56_pool56_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0270 : BasePool := (.leaf ⟨((-4375, -128, -3904), (-3200,
    3479, 3472), (2240,
    4720, -2665)), 3, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0271 : BasePool := (.leaf ⟨((3425, 2212, -4216), (100,
    5159,
    2788), (4760, -1700,
    2975)), 3, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0272 : BasePool := (.node gPool2p56_pool56_part_0270
    gPool2p56_pool56_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0273 : BasePool := (.leaf ⟨((-4385, -2776, -2732), (-760,
    -3425, 4700), (-3820,
    3868, 2201)), 3, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0274 : BasePool := (.leaf ⟨((2903, 40, -5096), (-3880,
    -3785, -2240), (-3304, 4480,
    -1847)), 4, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0275 : BasePool := (.node gPool2p56_pool56_part_0273
    gPool2p56_pool56_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0276 : BasePool := (.node gPool2p56_pool56_part_0272
    gPool2p56_pool56_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0277 : BasePool := (.leaf ⟨((935, 340, -5780), (-1516,
    5665,
    88), (5588,
    1480, 991)), 4, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0278 : BasePool := (.leaf ⟨((-4385, 3560, 1580), (2056,
    95,
    5492), (3308, 4660,
    -1319)), 4, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0279 : BasePool := (.node gPool2p56_pool56_part_0277
    gPool2p56_pool56_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0280 : BasePool := (.leaf ⟨((-5407, 1276, -1880), (-1724,
    857, 5540), (1480,
    5660, -415)), 4, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0281 : BasePool := (.leaf ⟨((-5065, 2560, 1480), (-2560,
    -2327, -4736), (-1480,
    -4736, 3127)), 4, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0282 : BasePool := (.node gPool2p56_pool56_part_0280
    gPool2p56_pool56_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0283 : BasePool := (.node gPool2p56_pool56_part_0279
    gPool2p56_pool56_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0284 : BasePool := (.node gPool2p56_pool56_part_0276
    gPool2p56_pool56_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0285 : BasePool := (.node gPool2p56_pool56_part_0269
    gPool2p56_pool56_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0286 : BasePool := (.leaf ⟨((-1055, -5764, 248),
    (4540, -985, -3580), (3560, -452, 4639)), 4, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0287 : BasePool := (.leaf ⟨((-4865, -700, 3200), (-2140,
    5017, -2156), (-2480, -2956, -4417)), 4, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0288 : BasePool := (.node gPool2p56_pool56_part_0286
    gPool2p56_pool56_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0289 : BasePool := (.leaf ⟨((-2975, -4760, 1700),
    (-5032, 2975, -476), (-476, -1700, -5593)), 2, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0290 : BasePool := (.leaf ⟨((2215, 5420, -340), (-3860,
    1313, -4216), (-3820, 1816, 4063)), 4, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0291 : BasePool := (.node gPool2p56_pool56_part_0289
    gPool2p56_pool56_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0292 : BasePool := (.node gPool2p56_pool56_part_0288
    gPool2p56_pool56_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0293 : BasePool := (.leaf ⟨((-1055, 5372,
    -2104), (3140, 2329, 4372), (4840, -340, -3295)), 4, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0294 : BasePool := (.leaf ⟨((665, -4604, -3572),
    (4060, 2945, -3040), (4180, -2128, 3521)), 4, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0295 : BasePool := (.node gPool2p56_pool56_part_0293
    gPool2p56_pool56_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0296 : BasePool := (.leaf ⟨((-5325, -2250,
    990), (-1206, 333, -5730), (2142, -5406, -765)), 0, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0297 : BasePool := (.leaf ⟨((2431, 1600, -5092),
    (2992, 4225, 2756), (4420, -3740, 935)), 2, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0298 : BasePool := (.node gPool2p56_pool56_part_0296
    gPool2p56_pool56_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0299 : BasePool := (.node gPool2p56_pool56_part_0295
    gPool2p56_pool56_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0300 : BasePool := (.node gPool2p56_pool56_part_0292
    gPool2p56_pool56_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0301 : BasePool := (.leaf ⟨((-425,
    2872, 5096), (-3400, -4279, 2128), (4760, -2800, 1975)), 2, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0302 : BasePool := (.leaf ⟨((5695, 1040,
    -940), (-1088, 5759, -220), (884, 388, 5785)), 4, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0303 : BasePool := (.node gPool2p56_pool56_part_0301
    gPool2p56_pool56_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0304 : BasePool := (.leaf ⟨((-935, 5380,
    2140), (-4420, 737, -3784), (-3740, -2216, 3937)), 1, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0305 : BasePool := (.leaf ⟨((4063, -340, -4216),
    (2516, -4505, 2788), (-3400, -3740, -2975)), 4, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0306 : BasePool := (.node gPool2p56_pool56_part_0304
    gPool2p56_pool56_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0307 : BasePool := (.node gPool2p56_pool56_part_0303
    gPool2p56_pool56_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0308 : BasePool := (.leaf ⟨((-4419,
    2370, 3042), (3570, 765, 4590), (1458, 5310, -2019)), 0, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0309 : BasePool := (.leaf ⟨((-5815, -760,
    80), (-136, 425, -5848), (752, -5800, -439)), 1, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0310 : BasePool := (.node gPool2p56_pool56_part_0308
    gPool2p56_pool56_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0311 : BasePool := (.leaf ⟨((-3383, 544,
    -4760), (544, 5833, 280), (4760, -280, -3415)), 1, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0312 : BasePool := (.leaf ⟨((-5065, -2872, 704),
    (1480, -3671, -4328), (2560, -3560, 3895)), 1, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0313 : BasePool := (.node gPool2p56_pool56_part_0311
    gPool2p56_pool56_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0314 : BasePool := (.node gPool2p56_pool56_part_0310
    gPool2p56_pool56_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0315 : BasePool := (.node gPool2p56_pool56_part_0307
    gPool2p56_pool56_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0316 : BasePool := (.node gPool2p56_pool56_part_0300
    gPool2p56_pool56_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0317 : BasePool := (.node gPool2p56_pool56_part_0285
    gPool2p56_pool56_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0318 : BasePool := (.leaf ⟨((-1943, 3040, -4624), (4000,
    -2615, -3400), (-3824, -4280, -1207)), 2, 2, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0319 : BasePool := (.leaf ⟨((-1207, -3400, 4624), (4280,
    2615, 3040), (-3824, 4000, 1943)), 2, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0320 : BasePool := (.node gPool2p56_pool56_part_0318
    gPool2p56_pool56_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0321 : BasePool := (.leaf ⟨((5735, -340, 1180), (620,
    -4063,
    -4184), (1060, 4216, -3937)), 2, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0322 : BasePool := (.leaf ⟨((3871, -2728, 3460), (-1240,
    3745, 4340), (-4228, -3596, 1895)), 3, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0323 : BasePool := (.node gPool2p56_pool56_part_0321
    gPool2p56_pool56_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0324 : BasePool := (.node gPool2p56_pool56_part_0320
    gPool2p56_pool56_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0325 : BasePool := (.leaf ⟨((-425, -1768, 5576), (-2600,
    -4951, -1768), (5240, -2600, -425)), 4, 5,
    1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0326 : BasePool := (.leaf ⟨((-2975, -4964, -952), (740,
    665,
    -5780), (5000, -3052, 289)), 2, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0327 : BasePool := (.node gPool2p56_pool56_part_0325
    gPool2p56_pool56_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0328 : BasePool := (.leaf ⟨((1369, 5500, 1508), (1892,
    1025,
    -5456), (-5380, 1760, -1535)), 2, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0329 : BasePool := (.leaf ⟨((2585, 5180, 940), (2980,
    -2303,
    4496), (4340, -1504, -3647)), 2, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0330 : BasePool := (.node gPool2p56_pool56_part_0328
    gPool2p56_pool56_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0331 : BasePool := (.node gPool2p56_pool56_part_0327
    gPool2p56_pool56_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0332 : BasePool := (.node gPool2p56_pool56_part_0324
    gPool2p56_pool56_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0333 : BasePool := (.leaf ⟨((-833, -4340, 3856), (5780,
    -985, 140), (544, 3820, 4417)), 1, 2, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0334 : BasePool := (.leaf ⟨((-2975, -4964, 952), (740,
    665,
    5780), (-5000, 3052, 289)), 1, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0335 : BasePool := (.node gPool2p56_pool56_part_0333
    gPool2p56_pool56_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0336 : BasePool := (.leaf ⟨((473, -2740, 5164), (-340,
    -5185, -2720), (5836, -80, -577)), 2, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0337 : BasePool := (.leaf ⟨((665, -5780, 740), (5620,
    833,
    1456), (-1540, 544, 5633)), 3, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0338 : BasePool := (.node gPool2p56_pool56_part_0336
    gPool2p56_pool56_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0339 : BasePool := (.node gPool2p56_pool56_part_0335
    gPool2p56_pool56_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0340 : BasePool := (.leaf ⟨((4895, -1540, 2840), (2492,
    5081, -1540), (-2056, 2492, 4895)), 1, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0341 : BasePool := (.leaf ⟨((-1433, -4844, -2980),
    (-5644,
    833, 1360), (-700, 3200, -4865)), 2, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0342 : BasePool := (.node gPool2p56_pool56_part_0340
    gPool2p56_pool56_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0343 : BasePool := (.leaf ⟨((-767, -2756, 5120), (-1244,
    -4967, -2860), (5680, -1460, 65)), 2, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0344 : BasePool := (.leaf ⟨((4223, 2560, -3164), (-1360,
    5185, 2380), (3836, -980, 4327)), 4, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0345 : BasePool := (.node gPool2p56_pool56_part_0343
    gPool2p56_pool56_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0346 : BasePool := (.node gPool2p56_pool56_part_0342
    gPool2p56_pool56_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0347 : BasePool := (.node gPool2p56_pool56_part_0339
    gPool2p56_pool56_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0348 : BasePool := (.node gPool2p56_pool56_part_0332
    gPool2p56_pool56_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0349 : BasePool := (.leaf ⟨((4063, 4216, 340), (1816,
    -1313,
    -5420), (-3820, 3860, -2215)),
    1, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0350 : BasePool := (.leaf ⟨((4385, -520, -3860), (-2600,
    3937, -3484), (2900, 4316, 2713)), 2, 5,
    9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0351 : BasePool := (.node gPool2p56_pool56_part_0349
    gPool2p56_pool56_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0352 : BasePool := (.leaf ⟨((-5185, -1580, -2240),
    (-2380,
    217, 5356), (-1360, 5644, -833)), 4,
    5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0353 : BasePool := (.leaf ⟨((5757, -774, 810), (810,
    5805,
    -210), (-774, 318, 5805)), 0, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0354 : BasePool := (.node gPool2p56_pool56_part_0352
    gPool2p56_pool56_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0355 : BasePool := (.node gPool2p56_pool56_part_0351
    gPool2p56_pool56_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0356 : BasePool := (.leaf ⟨((-4419, -3042, -2370),
    (-1458,
    -2019, 5310), (-3570, 4590, 765)), 0, 1,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0357 : BasePool := (.leaf ⟨((-1727, -236, -5600), (5236,
    2023, -1700), (2000, -5500, -385)), 1, 1, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0358 : BasePool := (.node gPool2p56_pool56_part_0356
    gPool2p56_pool56_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0359 : BasePool := (.leaf ⟨((-3455, 4540, 1360), (796,
    2215,
    -5372), (-4672, -2980, -1921)), 1, 2,
    4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0360 : BasePool := (.leaf ⟨((-4441, 380, 3812), (2012,
    -4735, 2816), (3260, 3440, 3455)), 1, 2, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0361 : BasePool := (.node gPool2p56_pool56_part_0359
    gPool2p56_pool56_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0362 : BasePool := (.node gPool2p56_pool56_part_0358
    gPool2p56_pool56_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0363 : BasePool := (.node gPool2p56_pool56_part_0355
    gPool2p56_pool56_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0364 : BasePool := (.leaf ⟨((4169, -4120, -208), (-3608,
    -3785, 2656), (-2000, -1760,
    -5225)), 1, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0365 : BasePool := (.leaf ⟨((5759, -220, 1088), (388,
    5785,
    -884), (-1040, 940, 5695)), 1,
    3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0366 : BasePool := (.node gPool2p56_pool56_part_0364
    gPool2p56_pool56_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0367 : BasePool := (.leaf ⟨((-961, 4448, -3700), (-3440,
    -3455, -3260), (-4652, 1636, 3175)),
    1, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0368 : BasePool := (.leaf ⟨((4735, -80, 3460), (2368,
    4351,
    -3140), (-2524, 3932, 3545)), 1, 4, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0369 : BasePool := (.node gPool2p56_pool56_part_0367
    gPool2p56_pool56_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0370 : BasePool := (.node gPool2p56_pool56_part_0366
    gPool2p56_pool56_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0371 : BasePool := (.leaf ⟨((985, -4340, 3820), (5780,
    833,
    -544), (-140, 3856, 4417)), 1,
    6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0372 : BasePool := (.leaf ⟨((-2335, -3460, -4120),
    (-3260,
    -2663, 4084), (-4280, 3916, -863)), 1, 6,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0373 : BasePool := (.node gPool2p56_pool56_part_0371
    gPool2p56_pool56_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0374 : BasePool := (.leaf ⟨((5705, -784, 1112), (1360,
    3145,
    -4760), (40, 4888, 3241)), 1, 6, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0375 : BasePool := (.leaf ⟨((935, -1516, 5588), (340,
    5665,
    1480), (-5780, 88, 991)), 1, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0376 : BasePool := (.node gPool2p56_pool56_part_0374
    gPool2p56_pool56_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0377 : BasePool := (.node gPool2p56_pool56_part_0373
    gPool2p56_pool56_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0378 : BasePool := (.node gPool2p56_pool56_part_0370
    gPool2p56_pool56_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0379 : BasePool := (.node gPool2p56_pool56_part_0363
    gPool2p56_pool56_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0380 : BasePool := (.node gPool2p56_pool56_part_0348
    gPool2p56_pool56_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0381 : BasePool := (.node gPool2p56_pool56_part_0317
    gPool2p56_pool56_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0382 : BasePool := (.leaf ⟨((-5593, 476, -1700), (-1276,
    -4993, 2800),
    (-1220, 3040, 4865)), 2, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0383 : BasePool := (.leaf ⟨((3671, -2872, -3560), (1480,
    5065, -2560), (4328,
    704, 3895)), 2, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0384 : BasePool := (.node gPool2p56_pool56_part_0382
    gPool2p56_pool56_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0385 : BasePool := (.leaf ⟨((-3785, 3880, 2240), (4312,
    2359, 3200), (1216,
    3712, -4375)), 2, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0386 : BasePool := (.leaf ⟨((863, 116, 5800), (-116,
    5863,
    -100), (-5800, -100,
    865)), 2, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0387 : BasePool := (.node gPool2p56_pool56_part_0385
    gPool2p56_pool56_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0388 : BasePool := (.node gPool2p56_pool56_part_0384
    gPool2p56_pool56_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0389 : BasePool := (.leaf ⟨((3239, -3052, 3820), (-4340,
    -3905, 560), (2252,
    -3136, -4415)), 2, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0390 : BasePool := (.leaf ⟨((5687, -1216, 760), (-1216,
    -5737, -80), (760, -80,
    -5815)), 2, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0391 : BasePool := (.node gPool2p56_pool56_part_0389
    gPool2p56_pool56_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0392 : BasePool := (.leaf ⟨((-4543, 1876, 3200), (3124,
    -793, 4900), (2000, 5500,
    -385)), 3, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0393 : BasePool := (.leaf ⟨((4447, 2600, -2804), (-3560,
    4385, -1580), (1396, 2900, 4903)),
    3, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0394 : BasePool := (.node gPool2p56_pool56_part_0392
    gPool2p56_pool56_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0395 : BasePool := (.node gPool2p56_pool56_part_0391
    gPool2p56_pool56_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0396 : BasePool := (.node gPool2p56_pool56_part_0388
    gPool2p56_pool56_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0397 : BasePool := (.leaf ⟨((-2719, 4840, 1892), (-3608,
    -3295, 3244),
    (3740, 340, 4505)), 3, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0398 : BasePool := (.leaf ⟨((2111, -5420, 752), (-4748,
    -2215, -2636), (2720,
    340, -5185)), 3, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0399 : BasePool := (.node gPool2p56_pool56_part_0397
    gPool2p56_pool56_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0400 : BasePool := (.leaf ⟨((-2905, -524, -5068), (2060,
    5215, -1720), (4660,
    -2632, -2399)), 3, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0401 : BasePool := (.leaf ⟨((289, -5848, -340), (-3560,
    95,
    -4660), (4652, 436,
    -3545)), 4, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0402 : BasePool := (.node gPool2p56_pool56_part_0400
    gPool2p56_pool56_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0403 : BasePool := (.node gPool2p56_pool56_part_0399
    gPool2p56_pool56_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0404 : BasePool := (.leaf ⟨((-2335, -3260, -4280), (4924,
    -3175, -268),
    (-2168, -3700, 4001)), 4, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0405 : BasePool := (.leaf ⟨((-3967, 2320, -3644), (-2720,
    -5185, -340),
    (-3356, 1460, 4583)), 4, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0406 : BasePool := (.node gPool2p56_pool56_part_0404
    gPool2p56_pool56_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0407 : BasePool := (.leaf ⟨((65, 2860, -5120), (-5044,
    -2585, -1508),
    (-2992, 4420, 2431)), 4, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0408 : BasePool := (.leaf ⟨((-3239, 4340, 2252), (-3052,
    -3905, 3136), (3820,
    560, 4415)), 4, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0409 : BasePool := (.node gPool2p56_pool56_part_0407
    gPool2p56_pool56_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0410 : BasePool := (.node gPool2p56_pool56_part_0406
    gPool2p56_pool56_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0411 : BasePool := (.node gPool2p56_pool56_part_0403
    gPool2p56_pool56_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0412 : BasePool := (.node gPool2p56_pool56_part_0396
    gPool2p56_pool56_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0413 : BasePool := (.leaf ⟨((-5287, -884, 2380),
    (-884, -4513, -3640), (2380, -3640, 3935)), 4, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0414 : BasePool := (.leaf ⟨((5815, 656, 392), (-560,
    5705, -1240), (-520, 1192, 5719)), 4, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0415 : BasePool := (.node gPool2p56_pool56_part_0413
    gPool2p56_pool56_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0416 : BasePool := (.leaf ⟨((-3647, 3904, -2420), (-1904,
    -4097, -3740), (-4180, -1540, 3815)), 1, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0417 : BasePool := (.leaf ⟨((-3455, -3440, -3260),
    (-2816,
    4735, -2012), (3812, 380, -4441)), 1, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0418 : BasePool := (.node gPool2p56_pool56_part_0416
    gPool2p56_pool56_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0419 : BasePool := (.node gPool2p56_pool56_part_0415
    gPool2p56_pool56_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0420 : BasePool := (.leaf ⟨((-3383, -544,
    -4760), (4256, -3017, -2680), (-2200, -5000, 2135)), 3, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0421 : BasePool := (.leaf ⟨((-857, 1724,
    -5540), (-1276, 5407, 1880), (5660, 1480, -415)), 3, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0422 : BasePool := (.node gPool2p56_pool56_part_0420
    gPool2p56_pool56_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0423 : BasePool := (.leaf ⟨((-73, -536,
    5840), (5864, 73, 80), (-80, 5840, 535)), 3, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0424 : BasePool := (.leaf ⟨((-3169, -1480, -4708), (4792,
    415, -3356), (1180, -5660, 985)), 1, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0425 : BasePool := (.node gPool2p56_pool56_part_0423
    gPool2p56_pool56_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0426 : BasePool := (.node gPool2p56_pool56_part_0422
    gPool2p56_pool56_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0427 : BasePool := (.node gPool2p56_pool56_part_0419
    gPool2p56_pool56_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0428 : BasePool := (.leaf ⟨((2593, -5224,
    -620), (-5176, -2657, 740), (-940, 220, -5785)), 3, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0429 : BasePool := (.leaf ⟨((4351, 3140, 2368),
    (3932, -3545, -2524), (80, 3460, -4735)), 3, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0430 : BasePool := (.node gPool2p56_pool56_part_0428
    gPool2p56_pool56_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0431 : BasePool := (.leaf ⟨((5805, 318, -774),
    (210, -5805, -810), (-810, 774, -5757)), 0, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0432 : BasePool := (.leaf ⟨((-5705, -40, -1360), (40,
    5855, -340), (1360, -340, -5695)), 4, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0433 : BasePool := (.node gPool2p56_pool56_part_0431
    gPool2p56_pool56_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0434 : BasePool := (.node gPool2p56_pool56_part_0430
    gPool2p56_pool56_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0435 : BasePool := (.leaf ⟨((1869, -4158, -3690),
    (-2142, -4131, 3570), (-5130, 210, -2835)), 0, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0436 : BasePool := (.leaf ⟨((-665, 4180, 4060), (-5420,
    1057, -1976), (-2140, -3976, 3743)), 1, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0437 : BasePool := (.node gPool2p56_pool56_part_0435
    gPool2p56_pool56_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0438 : BasePool := (.leaf ⟨((3383, -2720, 3944),
    (2720, 5065, 1160), (-3944, 1160, 4183)), 3, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0439 : BasePool := (.leaf ⟨((799, 4760, -3332), (2632,
    -3295, -4076), (-5180, -940, -2585)), 3, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0440 : BasePool := (.node gPool2p56_pool56_part_0438
    gPool2p56_pool56_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0441 : BasePool := (.node gPool2p56_pool56_part_0437
    gPool2p56_pool56_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0442 : BasePool := (.node gPool2p56_pool56_part_0434
    gPool2p56_pool56_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0443 : BasePool := (.node gPool2p56_pool56_part_0427
    gPool2p56_pool56_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0444 : BasePool := (.node gPool2p56_pool56_part_0412
    gPool2p56_pool56_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0445 : BasePool := (.leaf ⟨((-5815, -80, -760), (752,
    439,
    -5800), (136, -5848, -425)), 3, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0446 : BasePool := (.leaf ⟨((95, 4660, -3560), (-436,
    -3545,
    -4652), (-5848, 340, 289)), 4, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0447 : BasePool := (.node gPool2p56_pool56_part_0445
    gPool2p56_pool56_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0448 : BasePool := (.leaf ⟨((-1631, -908, 5560), (5620,
    -665, 1540), (392, 5756, 1055)), 1, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0449 : BasePool := (.leaf ⟨((1865,
    5560, -80), (-5176, 1705, -2168), (-2032, 760, 5449)), 4, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0450 : BasePool := (.node gPool2p56_pool56_part_0448
    gPool2p56_pool56_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0451 : BasePool := (.node gPool2p56_pool56_part_0447
    gPool2p56_pool56_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0452 : BasePool := (.leaf ⟨((3745, 4340, -1240), (-3596,
    1895, -4228), (-2728, 3460, 3871)), 4, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0453 : BasePool := (.leaf ⟨((1481, 3040, -4792), (-5408,
    -745, -2144), (-1720, 4960, 2615)), 3, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0454 : BasePool := (.node gPool2p56_pool56_part_0452
    gPool2p56_pool56_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0455 : BasePool := (.leaf ⟨((2637, 5166, -870), (4770,
    -1965, 2790), (2166, -1962, -5085)), 0, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0456 : BasePool := (.leaf ⟨((-833, -5780, 544), (4340,
    -985,
    -3820), (3856, -140, 4417)), 1, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0457 : BasePool := (.node gPool2p56_pool56_part_0455
    gPool2p56_pool56_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0458 : BasePool := (.node gPool2p56_pool56_part_0454
    gPool2p56_pool56_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0459 : BasePool := (.node gPool2p56_pool56_part_0451
    gPool2p56_pool56_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0460 : BasePool := (.leaf ⟨((-3455, -1360, -4540), (544,
    -5695, 1292), (-4708, 340, 3481)), 4, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0461 : BasePool := (.leaf ⟨((4135, -2860, 3020), (-4084,
    -1985, 3712), (-788, -4720, -3391)), 4, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0462 : BasePool := (.node gPool2p56_pool56_part_0460
    gPool2p56_pool56_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0463 : BasePool := (.leaf ⟨((833, 5620, 1456), (-5780,
    665,
    740), (544, -1540, 5633)), 4, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0464 : BasePool := (.leaf ⟨((-65, -5680, 1460), (1312,
    1409,
    5540), (-5716, 388, 1255)), 4, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0465 : BasePool := (.node gPool2p56_pool56_part_0463
    gPool2p56_pool56_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0466 : BasePool := (.node gPool2p56_pool56_part_0462
    gPool2p56_pool56_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0467 : BasePool := (.leaf ⟨((-1207, 1360, -5576), (-4624,
    3145, 1768), (3400, 4760, 425)), 4, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0468 : BasePool := (.leaf ⟨((577, 2720, -5164), (-80,
    -5185,
    -2740), (-5836, 340, -473)), 4, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0469 : BasePool := (.node gPool2p56_pool56_part_0467
    gPool2p56_pool56_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0470 : BasePool := (.leaf ⟨((2975, -4216, 2788), (-3400,
    -4063, -2516), (3740, -340, -4505)), 2, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0471 : BasePool := (.leaf ⟨((-2023, 4964, 2380), (1700,
    2975, -4760), (-5236, -952, -2465)), 2, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0472 : BasePool := (.node gPool2p56_pool56_part_0470
    gPool2p56_pool56_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0473 : BasePool := (.node gPool2p56_pool56_part_0469
    gPool2p56_pool56_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0474 : BasePool := (.node gPool2p56_pool56_part_0466
    gPool2p56_pool56_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0475 : BasePool := (.node gPool2p56_pool56_part_0459
    gPool2p56_pool56_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0476 : BasePool := (.leaf ⟨((-1155, 1710, 5490), (-5742,
    -45, -1194), (-306, -5610,
    1683)), 0, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0477 : BasePool := (.leaf ⟨((-3651, -810, 4518), (-4230,
    2835, -2910), (-1782, -5070,
    -2349)), 0, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0478 : BasePool := (.node gPool2p56_pool56_part_0476
    gPool2p56_pool56_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0479 : BasePool := (.leaf ⟨((-985, 5780, 140), (2452,
    289,
    5320), (5236, 952,
    -2465)), 1, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0480 : BasePool := (.leaf ⟨((-3545, 3460, -3140), (3068,
    -1249, -4840), (-3524, -4568,
    -1055)), 1, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0481 : BasePool := (.node gPool2p56_pool56_part_0479
    gPool2p56_pool56_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0482 : BasePool := (.node gPool2p56_pool56_part_0478
    gPool2p56_pool56_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0483 : BasePool := (.leaf ⟨((2215, -5372, 796), (2980,
    1921,
    4672),
    (-4540, -1360, 3455)), 1, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0484 : BasePool := (.leaf ⟨((-5185, -2380, -1360), (-980,
    4327, -3836),
    (2560, -3164, -4223)), 1, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0485 : BasePool := (.node gPool2p56_pool56_part_0483
    gPool2p56_pool56_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0486 : BasePool := (.leaf ⟨((-5695, -544, 1292), (-1040,
    -1985,
    -5420), (940, -5492, 1831)), 1, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0487 : BasePool := (.leaf ⟨((-4865, 700, -3200), (2140,
    5017, -2156),
    (2480, -2956, -4417)), 1, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0488 : BasePool := (.node gPool2p56_pool56_part_0486
    gPool2p56_pool56_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0489 : BasePool := (.node gPool2p56_pool56_part_0485
    gPool2p56_pool56_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0490 : BasePool := (.node gPool2p56_pool56_part_0482
    gPool2p56_pool56_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0491 : BasePool := (.leaf ⟨((-4225, 3524, -2032),
    (-740, 2215, 5380), (4000, 4132, -1151)), 1, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0492 : BasePool := (.leaf ⟨((2497, -704, -5260), (-5296,
    -703, -2420), (-340, 5780, -935)), 2, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0493 : BasePool := (.node gPool2p56_pool56_part_0491
    gPool2p56_pool56_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0494 : BasePool := (.leaf ⟨((-4063, 2516, 3400), (2284,
    -2663, 4700), (3560, 4580, 865)), 2, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0495 : BasePool := (.leaf ⟨((-5441, -80, -2188), (1088,
    -5185,
    -2516), (-1900, -2740, 4825)), 2, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0496 : BasePool := (.node gPool2p56_pool56_part_0494
    gPool2p56_pool56_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0497 : BasePool := (.node gPool2p56_pool56_part_0493
    gPool2p56_pool56_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0498 : BasePool := (.leaf ⟨((5159, 2420, -1388),
    (-2612, 5215, -616), (980, 1160, 5665)), 2, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0499 : BasePool := (.leaf ⟨((-1433, 5380, 1844), (-5660,
    -1535, 80), (556, -1760, 5567)), 2, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0500 : BasePool := (.node gPool2p56_pool56_part_0498
    gPool2p56_pool56_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0501 : BasePool := (.leaf ⟨((-5759, -1040, -388), (1088,
    -5695, -884), (-220, -940, 5785)), 2, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0502 : BasePool := (.leaf ⟨((5287, -2516, -340), (1684,
    4063,
    -3880), (1900, 3400, 4385)), 2, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0503 : BasePool := (.node gPool2p56_pool56_part_0501
    gPool2p56_pool56_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0504 : BasePool := (.node gPool2p56_pool56_part_0500
    gPool2p56_pool56_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0505 : BasePool := (.node gPool2p56_pool56_part_0497
    gPool2p56_pool56_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0506 : BasePool := (.node gPool2p56_pool56_part_0490
    gPool2p56_pool56_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0507 : BasePool := (.node gPool2p56_pool56_part_0475
    gPool2p56_pool56_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0508 : BasePool := (.node gPool2p56_pool56_part_0444
    gPool2p56_pool56_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0509 : BasePool := (.node gPool2p56_pool56_part_0381
    gPool2p56_pool56_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p56_pool56_part_0510 : BasePool := (.node gPool2p56_pool56_part_0254
    gPool2p56_pool56_part_0509)

/-- Generated certificate root. -/
noncomputable def pool56 : BasePool := gPool2p56_pool56_part_0510

theorem pool56_ok : poolValid 17 23 dirs17 dirs23 pool56 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
