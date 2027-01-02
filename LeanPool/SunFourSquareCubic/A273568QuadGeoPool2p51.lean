/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p51 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool51` for the quad geo pool2p51 case. -/
noncomputable abbrev gPool2p51_pool51Part0000 : BasePool := (.leaf ⟨((2023, -4964, 2380), (-964,
    2177, 5360), (-5420, -2240, -65)), 1, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0001 : BasePool := (.leaf ⟨((-1985, -2420, 4960), (-5332,
    2201,
    -1060), (-1424, -4868, -2945)), 1, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0002 : BasePool := (.node gPool2p51_pool51Part0000
    gPool2p51_pool51Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0003 : BasePool := (.leaf ⟨((2465, -5236, -952), (-140,
    985, -5780), (5320, 2452, 289)), 1, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0004 : BasePool := (.leaf ⟨((-1055, 4540, 3560), (1852,
    -3161,
    4580), (5464, 1948, -865)), 2, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0005 : BasePool := (.node gPool2p51_pool51Part0003
    gPool2p51_pool51Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0006 : BasePool := (.node gPool2p51_pool51Part0002
    gPool2p51_pool51Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0007 : BasePool := (.leaf ⟨((287, 4184, -4100), (-5816,
    -287, -700), (-700, 4100, 4135)), 2, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0008 : BasePool := (.leaf ⟨((4135, 700, 4100), (4100,
    287,
    -4184), (-700, 5816, -287)), 2, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0009 : BasePool := (.node gPool2p51_pool51Part0007
    gPool2p51_pool51Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0010 : BasePool := (.leaf ⟨((-5785, -220, 940), (740,
    2657,
    5176), (-620, 5224, -2593)), 2, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0011 : BasePool := (.leaf ⟨((-4279, -3728, -1480),
    (-2320,
    535, 5360),
    (-3272, 4496, -1865)), 3, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0012 : BasePool := (.node gPool2p51_pool51Part0010
    gPool2p51_pool51Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0013 : BasePool := (.node gPool2p51_pool51Part0009
    gPool2p51_pool51Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0014 : BasePool := (.node gPool2p51_pool51Part0006
    gPool2p51_pool51Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0015 : BasePool := (.leaf ⟨((-1921, -5372, -1360),
    (2980, -2215, 4540), (-4672, 796, 3455)), 3, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0016 : BasePool := (.leaf ⟨((-2975, -4900, 1240), (-4828,
    2329, -2380), (1496, -2228, -5215)), 3, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0017 : BasePool := (.node gPool2p51_pool51Part0015
    gPool2p51_pool51Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0018 : BasePool := (.leaf ⟨((5185, 2636, -752), (-340,
    2215, 5420), (2720, -4748, 2111)), 3, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0019 : BasePool := (.leaf ⟨((1225, 3200, 4760), (-2368,
    -4151,
    3400), (5224, -2632, 425)), 4, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0020 : BasePool := (.node gPool2p51_pool51Part0018
    gPool2p51_pool51Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0021 : BasePool := (.node gPool2p51_pool51Part0017
    gPool2p51_pool51Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0022 : BasePool := (.leaf ⟨((-3455, 3440, 3260),
    (-4448, -961, -3700), (-1636, -4652, 3175)), 4, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0023 : BasePool := (.leaf ⟨((863, 3916, -4280),
    (4084, 2663, 3260), (4120, -3460, -2335)), 4, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0024 : BasePool := (.node gPool2p51_pool51Part0022
    gPool2p51_pool51Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0025 : BasePool := (.leaf ⟨((-935, -340, 5780),
    (4940, 3007, 976), (-3020, 5024, -193)), 4, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0026 : BasePool := (.leaf ⟨((5185, -2608, -844), (-2720,
    -5119, -892), (-340, 1180, -5735)), 4, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0027 : BasePool := (.node gPool2p51_pool51Part0025
    gPool2p51_pool51Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0028 : BasePool := (.node gPool2p51_pool51Part0024
    gPool2p51_pool51Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0029 : BasePool := (.node gPool2p51_pool51Part0021
    gPool2p51_pool51Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0030 : BasePool := (.node gPool2p51_pool51Part0014
    gPool2p51_pool51Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0031 : BasePool := (.leaf ⟨((-4865, -2480, 2140), (-3200,
    4417, -2156), (-700, -2956, -5017)), 1, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0032 : BasePool := (.leaf ⟨((4505, -340, 3740), (2516,
    -4063, -3400), (2788, 4216, -2975)), 1, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0033 : BasePool := (.node gPool2p51_pool51Part0031
    gPool2p51_pool51Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0034 : BasePool := (.leaf ⟨((-4681, -2992, 1880), (-3440,
    3145, -3560), (808, -3944, -4265)), 1, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0035 : BasePool := (.leaf ⟨((5735, -1180, -340), (1060,
    3937, 4216), (-620, -4184, 4063)), 1, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0036 : BasePool := (.node gPool2p51_pool51Part0034
    gPool2p51_pool51Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0037 : BasePool := (.node gPool2p51_pool51Part0033
    gPool2p51_pool51Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0038 : BasePool := (.leaf ⟨((-3937, -3484, -2600),
    (-4316,
    2713, 2900), (-520, 3860, -4385)), 2, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0039 : BasePool := (.leaf ⟨((-2201, -2732, 4700), (3820,
    -4385, -760), (3868, 2776, 3425)), 2, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0040 : BasePool := (.node gPool2p51_pool51Part0038
    gPool2p51_pool51Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0041 : BasePool := (.leaf ⟨((-3935, 280, -4340), (-3640,
    -3415, 3080), (-2380, 4760, 2465)), 1, 0, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0042 : BasePool := (.leaf ⟨((-473, -5836, -340), (-5164,
    577, -2720), (2740, 80, -5185)), 4, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0043 : BasePool := (.node gPool2p51_pool51Part0041
    gPool2p51_pool51Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0044 : BasePool := (.node gPool2p51_pool51Part0040
    gPool2p51_pool51Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0045 : BasePool := (.node gPool2p51_pool51Part0037
    gPool2p51_pool51Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0046 : BasePool := (.leaf ⟨((4865, -1700, 2800), (-3260,
    -2023, 4436), (-320, -5236,
    -2623)), 4, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0047 : BasePool := (.leaf ⟨((1155, -5418, -1926), (-3690,
    -2205, 3990), (-4410, 426,
    -3843)), 0, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0048 : BasePool := (.node gPool2p51_pool51Part0046
    gPool2p51_pool51Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0049 : BasePool := (.leaf ⟨((2335, 1220, -5240), (-3260,
    4865, -320), (4280, 3040,
    2615)), 3, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0050 : BasePool := (.leaf ⟨((-1369, 1892, -5380), (-5500,
    1025, 1760), (1508, 5456, 1535)),
    1, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0051 : BasePool := (.node gPool2p51_pool51Part0049
    gPool2p51_pool51Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0052 : BasePool := (.node gPool2p51_pool51Part0048
    gPool2p51_pool51Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0053 : BasePool := (.leaf ⟨((-65, 784, 5812), (2240,
    5375,
    -700), (-5420, 2212,
    -359)), 1, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0054 : BasePool := (.leaf ⟨((4825, 1396, 3028), (2740,
    1375,
    -5000), (-1900, 5528, 479)),
    1, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0055 : BasePool := (.node gPool2p51_pool51Part0053
    gPool2p51_pool51Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0056 : BasePool := (.leaf ⟨((-4415, 2740, -2720), (-3860,
    -3047, 3196), (80, 4196, 4097)),
    1, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0057 : BasePool := (.leaf ⟨((1225, -5600, -1240), (-5728,
    -1129, -560), (296, 1328, -5705)), 2, 1,
    9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0058 : BasePool := (.node gPool2p51_pool51Part0056
    gPool2p51_pool51Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0059 : BasePool := (.node gPool2p51_pool51Part0055
    gPool2p51_pool51Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0060 : BasePool := (.node gPool2p51_pool51Part0052
    gPool2p51_pool51Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0061 : BasePool := (.node gPool2p51_pool51Part0045
    gPool2p51_pool51Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0062 : BasePool := (.node gPool2p51_pool51Part0030
    gPool2p51_pool51Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0063 : BasePool := (.leaf ⟨((-89, -5852, 380), (380,
    -385,
    -5840),
    (5852, -64, 385)), 2, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0064 : BasePool := (.leaf ⟨((2329, 172, -5380), (-340,
    5855,
    40), (5372, 296,
    2335)), 2, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0065 : BasePool := (.node gPool2p51_pool51Part0063
    gPool2p51_pool51Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0066 : BasePool := (.leaf ⟨((-1025, -4400, 3740), (5632,
    -1601, -340), (1276,
    3532, 4505)), 2, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0067 : BasePool := (.leaf ⟨((-1255, 2156, 5308), (4340,
    3905, -560), (-3740, 3808,
    -2431)), 2, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0068 : BasePool := (.node gPool2p51_pool51Part0066
    gPool2p51_pool51Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0069 : BasePool := (.node gPool2p51_pool51Part0065
    gPool2p51_pool51Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0070 : BasePool := (.leaf ⟨((863, -4916, 3080), (3316,
    -2137, -4340),
    (4760, 2380, 2465)), 3, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0071 : BasePool := (.leaf ⟨((-935, 548, 5764), (4420,
    3839,
    352), (-3740,
    4400, -1025)), 3, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0072 : BasePool := (.node gPool2p51_pool51Part0070
    gPool2p51_pool51Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0073 : BasePool := (.leaf ⟨((3785, 4480, -40), (2240,
    -1847,
    5096), (3880,
    -3304, -2903)), 3, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0074 : BasePool := (.leaf ⟨((-3017, -544, 5000), (-4256,
    3383, -2200), (-2680,
    -4760, -2135)), 4, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0075 : BasePool := (.node gPool2p51_pool51Part0073
    gPool2p51_pool51Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0076 : BasePool := (.node gPool2p51_pool51Part0072
    gPool2p51_pool51Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0077 : BasePool := (.node gPool2p51_pool51Part0069
    gPool2p51_pool51Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0078 : BasePool := (.leaf ⟨((-5705, 656, -1192), (-560,
    -5815, -520), (-1240, -392, 5719)), 4, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0079 : BasePool := (.leaf ⟨((-4735, 380, 3440), (-2012,
    4441,
    -3260), (-2816, -3812, -3455)), 1, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0080 : BasePool := (.node gPool2p51_pool51Part0078
    gPool2p51_pool51Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0081 : BasePool := (.leaf ⟨((-5715, 1194, -558), (870,
    5283, 2394), (990, 2250, -5325)), 0, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0082 : BasePool := (.leaf ⟨((-1683, -306, -5610), (-4050,
    4125,
    990), (3894, 4158, -1395)), 0, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0083 : BasePool := (.node gPool2p51_pool51Part0081
    gPool2p51_pool51Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0084 : BasePool := (.node gPool2p51_pool51Part0080
    gPool2p51_pool51Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0085 : BasePool := (.leaf ⟨((4007, -2524, -3460),
    (-3076, -4993, 80), (-2980, 1760, -4735)), 1, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0086 : BasePool := (.leaf ⟨((2359, 4312, -3200), (3880,
    -3785, -2240), (-3712, -1216, -4375)), 1, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0087 : BasePool := (.node gPool2p51_pool51Part0085
    gPool2p51_pool51Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0088 : BasePool := (.leaf ⟨((-5065, 1160, 2720),
    (-2936, -2615, -4352), (352, -5120, 2839)), 1, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0089 : BasePool := (.leaf ⟨((3425, -760, 4700), (-2936,
    -4895, 1348), (3748, -3140, -3239)), 1, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0090 : BasePool := (.node gPool2p51_pool51Part0088
    gPool2p51_pool51Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0091 : BasePool := (.node gPool2p51_pool51Part0087
    gPool2p51_pool51Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0092 : BasePool := (.node gPool2p51_pool51Part0084
    gPool2p51_pool51Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0093 : BasePool := (.node gPool2p51_pool51Part0077
    gPool2p51_pool51Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0094 : BasePool := (.leaf ⟨((-935, -1220, -5660), (-4828,
    3329, 80), (3196, 4672, -1535)), 1, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0095 : BasePool := (.leaf ⟨((5705,
    1064, 848), (40, -3785, 4480), (1360, -4352, -3689)), 1, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0096 : BasePool := (.node gPool2p51_pool51Part0094
    gPool2p51_pool51Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0097 : BasePool := (.leaf ⟨((-1985,
    2420, 4960), (5332, 2201, 1060), (-1424, 4868, -2945)), 3, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0098 : BasePool := (.leaf ⟨((2303, 604,
    5360), (3004, 4697, -1820), (-4480, 3460, 1535)), 3, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0099 : BasePool := (.node gPool2p51_pool51Part0097
    gPool2p51_pool51Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0100 : BasePool := (.node gPool2p51_pool51Part0096
    gPool2p51_pool51Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0101 : BasePool := (.leaf ⟨((5593, -1276, -1220), (476,
    4993, -3040), (1700, 2800, 4865)), 3, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0102 : BasePool := (.leaf ⟨((-217, -1580, -5644), (-2380,
    5185, -1360), (5356, 2240, -833)), 3, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0103 : BasePool := (.node gPool2p51_pool51Part0101
    gPool2p51_pool51Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0104 : BasePool := (.leaf ⟨((2303, 2980, 4496), (5180,
    -2585, -940), (1504, 4340, -3647)), 3, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0105 : BasePool := (.leaf ⟨((-2593, 940, -5176), (620,
    5785,
    740), (5224, -220, -2657)), 3, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0106 : BasePool := (.node gPool2p51_pool51Part0104
    gPool2p51_pool51Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0107 : BasePool := (.node gPool2p51_pool51Part0103
    gPool2p51_pool51Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0108 : BasePool := (.node gPool2p51_pool51Part0100
    gPool2p51_pool51Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0109 : BasePool := (.leaf ⟨((-2249, -1768, -5120), (4840,
    -3145, -1040), (-2432, -4624, 2665)), 3, 4, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0110 : BasePool := (.leaf ⟨((-3161, 4580, -1852), (1948,
    -865, -5464), (-4540, -3560, -1055)), 4, 3, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0111 : BasePool := (.node gPool2p51_pool51Part0109
    gPool2p51_pool51Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0112 : BasePool := (.leaf ⟨((3785, -40, -4480), (-1064,
    -5705, -848), (-4352, 1360, -3689)), 1, 3,
    11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0113 : BasePool := (.leaf ⟨((1985, -2860, 4720), (4084,
    4135, 788), (-3712, 3020, 3391)), 2, 3, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0114 : BasePool := (.node gPool2p51_pool51Part0112
    gPool2p51_pool51Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0115 : BasePool := (.node gPool2p51_pool51Part0111
    gPool2p51_pool51Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0116 : BasePool := (.leaf ⟨((-4903, -2804, 1580), (1396,
    -4447, -3560), (2900, -2600,
    4385)), 3, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0117 : BasePool := (.leaf ⟨((-1827, 4986, 2490), (810,
    -2355, 5310), (5514, 1998, 45)), 0,
    4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0118 : BasePool := (.node gPool2p51_pool51Part0116
    gPool2p51_pool51Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0119 : BasePool := (.leaf ⟨((-3073, 560, 4964), (3040,
    -4415, 2380), (3964, 3820, 2023)), 1,
    3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0120 : BasePool := (.leaf ⟨((4609, 2320, 2788), (-1088,
    5185, -2516), (-3460, 1460, 4505)), 1, 3, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0121 : BasePool := (.node gPool2p51_pool51Part0119
    gPool2p51_pool51Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0122 : BasePool := (.node gPool2p51_pool51Part0118
    gPool2p51_pool51Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0123 : BasePool := (.node gPool2p51_pool51Part0115
    gPool2p51_pool51Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0124 : BasePool := (.node gPool2p51_pool51Part0108
    gPool2p51_pool51Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0125 : BasePool := (.node gPool2p51_pool51Part0093
    gPool2p51_pool51Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0126 : BasePool := (.node gPool2p51_pool51Part0062
    gPool2p51_pool51Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0127 : BasePool := (.leaf ⟨((-1255, 3740, 4340), (5308,
    2431, -560), (-2156, 3808, -3905)), 1, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0128 : BasePool := (.leaf ⟨((3839, 548, 4400), (4420,
    -935,
    -3740), (352, 5764, -1025)), 1, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0129 : BasePool := (.node gPool2p51_pool51Part0127
    gPool2p51_pool51Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0130 : BasePool := (.leaf ⟨((-4033, 980, 4144), (-140,
    -5735,
    1220), (4256, 740, 3967)), 2, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0131 : BasePool := (.leaf ⟨((-2975, 3400, 3740), (-3592,
    1631, -4340),
    (-3556, -4492, 1255)), 2, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0132 : BasePool := (.node gPool2p51_pool51Part0130
    gPool2p51_pool51Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0133 : BasePool := (.node gPool2p51_pool51Part0129
    gPool2p51_pool51Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0134 : BasePool := (.leaf ⟨((1367, -2056, -5320), (2744,
    5033, -1240), (5000, -2200, 2135)), 1, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0135 : BasePool := (.leaf ⟨((3383, 4256, -2200), (544,
    -3017,
    -5000), (-4760, 2680, -2135)), 1, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0136 : BasePool := (.node gPool2p51_pool51Part0134
    gPool2p51_pool51Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0137 : BasePool := (.leaf ⟨((4417, 3200, -2156), (2480,
    -4865, -2140), (-2956, 700, -5017)), 3, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0138 : BasePool := (.leaf ⟨((4327, 3164, 2380), (-3836,
    4223,
    1360), (-980, -2560, 5185)), 3, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0139 : BasePool := (.node gPool2p51_pool51Part0137
    gPool2p51_pool51Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0140 : BasePool := (.node gPool2p51_pool51Part0136
    gPool2p51_pool51Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0141 : BasePool := (.node gPool2p51_pool51Part0133
    gPool2p51_pool51Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0142 : BasePool := (.leaf ⟨((-665, 5420,
    2140), (-5068, -1601, 2480), (2876, -1568, 4865)), 3, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0143 : BasePool := (.leaf ⟨((5185, -2516,
    -1088), (-2380, -5287, 884), (-1360, -340, -5695)), 1, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0144 : BasePool := (.node gPool2p51_pool51Part0142
    gPool2p51_pool51Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0145 : BasePool := (.leaf ⟨((425, -5576,
    -1768), (-3400, 1207, -4624), (4760, 1360, -3145)), 3, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0146 : BasePool := (.leaf ⟨((-765, -4590,
    -3570), (-5778, 1005, -54), (654, 3510, -4653)), 0, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0147 : BasePool := (.node gPool2p51_pool51Part0145
    gPool2p51_pool51Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0148 : BasePool := (.node gPool2p51_pool51Part0144
    gPool2p51_pool51Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0149 : BasePool := (.leaf ⟨((-5471, 760, 1972), (-472,
    4895,
    -3196), (-2060, -3140, -4505)), 1, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0150 : BasePool := (.leaf ⟨((2177, 5360, -964), (2240,
    65,
    5420), (4964, -2380, -2023)), 1, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0151 : BasePool := (.node gPool2p51_pool51Part0149
    gPool2p51_pool51Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0152 : BasePool := (.leaf ⟨((-73, 5840, 536), (80, -535,
    5840), (5864, 80, -73)), 1, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0153 : BasePool := (.leaf ⟨((-3679, 1460,
    4328), (-1972, 4505, -3196), (-4120, -3460, -2335)), 1, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0154 : BasePool := (.node gPool2p51_pool51Part0152
    gPool2p51_pool51Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0155 : BasePool := (.node gPool2p51_pool51Part0151
    gPool2p51_pool51Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0156 : BasePool := (.node gPool2p51_pool51Part0148
    gPool2p51_pool51Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0157 : BasePool := (.node gPool2p51_pool51Part0141
    gPool2p51_pool51Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0158 : BasePool := (.leaf ⟨((3689, -4480, 848), (-4352,
    -3785, -1064), (1360, 40, -5705)), 1, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0159 : BasePool := (.leaf ⟨((703, -5504, 1900), (-4496,
    703,
    3700), (-3700, -1900, -4135)), 1, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0160 : BasePool := (.node gPool2p51_pool51Part0158
    gPool2p51_pool51Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0161 : BasePool := (.leaf ⟨((665, 5780, 740), (-5620,
    833,
    -1456), (-1540, -544, 5633)), 1, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0162 : BasePool := (.leaf ⟨((-2615, -5240, -320), (-5000,
    2377, 1936), (-1600, 1136, -5527)), 1, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0163 : BasePool := (.node gPool2p51_pool51Part0161
    gPool2p51_pool51Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0164 : BasePool := (.node gPool2p51_pool51Part0160
    gPool2p51_pool51Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0165 : BasePool := (.leaf ⟨((-665, 5068, -2876), (-5420,
    -1601, -1568), (-2140, 2480, 4865)), 1, 5, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0166 : BasePool := (.leaf ⟨((2975, 3932, 3176), (-1700,
    4249, -3668), (-4760, 940, 3295)), 1, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0167 : BasePool := (.node gPool2p51_pool51Part0165
    gPool2p51_pool51Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0168 : BasePool := (.leaf ⟨((-1025, -5456, -1892),
    (-1760,
    -1535, 5380), (-5500, 1508, -1369)), 1, 6, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0169 : BasePool := (.leaf ⟨((3175, -4652, 1636), (-3700,
    -961, 4448), (-3260, -3440, -3455)), 1, 6, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0170 : BasePool := (.node gPool2p51_pool51Part0168
    gPool2p51_pool51Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0171 : BasePool := (.node gPool2p51_pool51Part0167
    gPool2p51_pool51Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0172 : BasePool := (.node gPool2p51_pool51Part0164
    gPool2p51_pool51Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0173 : BasePool := (.leaf ⟨((2975, 3176, 3932), (-4760,
    3295, 940), (-1700, -3668,
    4249)), 1, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0174 : BasePool := (.leaf ⟨((-4951, 2600, 1768), (1768,
    -425, 5576), (2600, 5240, -425)),
    2, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0175 : BasePool := (.node gPool2p51_pool51Part0173
    gPool2p51_pool51Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0176 : BasePool := (.leaf ⟨((-2327, 2560, 4736), (-2560,
    -5065, 1480), (4736, -1480,
    3127)), 2, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0177 : BasePool := (.leaf ⟨((-3145, -4840, -1040), (3944,
    -1705, -3992), (2992, -2840,
    4169)), 2, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0178 : BasePool := (.node gPool2p51_pool51Part0176
    gPool2p51_pool51Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0179 : BasePool := (.node gPool2p51_pool51Part0175
    gPool2p51_pool51Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0180 : BasePool := (.leaf ⟨((5471, -1528, -1460), (1720,
    865, 5540),
    (-1228, -5596, 1255)), 2, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0181 : BasePool := (.leaf ⟨((4265, -808, -3944), (-1880,
    4681, -2992), (3560,
    3440, 3145)), 2, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0182 : BasePool := (.node gPool2p51_pool51Part0180
    gPool2p51_pool51Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0183 : BasePool := (.leaf ⟨((-1895, -3596, -4228), (4340,
    -3745, 1240),
    (-3460, -2728, 3871)), 2, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0184 : BasePool := (.leaf ⟨((935, 5780, 340), (-2420,
    703,
    -5296), (-5260,
    704, 2497)), 2, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0185 : BasePool := (.node gPool2p51_pool51Part0183
    gPool2p51_pool51Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0186 : BasePool := (.node gPool2p51_pool51Part0182
    gPool2p51_pool51Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0187 : BasePool := (.node gPool2p51_pool51Part0179
    gPool2p51_pool51Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0188 : BasePool := (.node gPool2p51_pool51Part0172
    gPool2p51_pool51Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0189 : BasePool := (.node gPool2p51_pool51Part0157
    gPool2p51_pool51Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0190 : BasePool := (.leaf ⟨((4135, -788,
    -4084), (-3020, 3391, -3712), (2860, 4720, 1985)), 2, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0191 : BasePool := (.leaf ⟨((1207, 2480, 5176),
    (1360, 5015, -2720), (-5576, 1760, 457)), 3, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0192 : BasePool := (.node gPool2p51_pool51Part0190
    gPool2p51_pool51Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0193 : BasePool := (.leaf ⟨((-4097, 3740, -1904),
    (1540, 3815, 4180), (3904, 2420, -3647)), 3, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0194 : BasePool := (.leaf ⟨((1129, -5680, 928), (5072,
    535, -2896), (2720, 1360, 5015)), 3, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0195 : BasePool := (.node gPool2p51_pool51Part0193
    gPool2p51_pool51Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0196 : BasePool := (.node gPool2p51_pool51Part0192
    gPool2p51_pool51Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0197 : BasePool := (.leaf ⟨((865, -1720, -5540),
    (1528, 5471, -1460), (5596, -1228, 1255)), 3, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0198 : BasePool := (.leaf ⟨((2777, -3836, -3460),
    (-1636, 3073, -4720), (4900, 3200, 385)), 3, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0199 : BasePool := (.node gPool2p51_pool51Part0197
    gPool2p51_pool51Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0200 : BasePool := (.leaf ⟨((-5785, 388, 884),
    (-220, -5759, 1088), (940, 1040, 5695)), 3, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0201 : BasePool := (.leaf ⟨((-4385, 872, 3796), (-3880,
    -479, -4372), (-340, -5780, 935)), 3, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0202 : BasePool := (.node gPool2p51_pool51Part0200
    gPool2p51_pool51Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0203 : BasePool := (.node gPool2p51_pool51Part0199
    gPool2p51_pool51Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0204 : BasePool := (.node gPool2p51_pool51Part0196
    gPool2p51_pool51Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0205 : BasePool := (.leaf ⟨((-2585,
    -3580, -3860), (220, 4223, -4064), (5260, -1936, -1727)), 3, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0206 : BasePool := (.leaf ⟨((-1855,
    -4940, 2560), (-364, -2585, -5252), (5552, -1820, 511)), 4, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0207 : BasePool := (.node gPool2p51_pool51Part0205
    gPool2p51_pool51Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0208 : BasePool := (.leaf ⟨((-863,
    -4120, -4084), (-4280, -2335, 3260), (-3916, 3460, -2663)), 4, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0209 : BasePool := (.leaf ⟨((-4609,
    3460, -1088), (2788, 4505, 2516), (2320, 1460, -5185)), 4, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0210 : BasePool := (.node gPool2p51_pool51Part0208
    gPool2p51_pool51Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0211 : BasePool := (.node gPool2p51_pool51Part0207
    gPool2p51_pool51Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0212 : BasePool := (.leaf ⟨((745, -3040, -4960), (-544,
    -5015, 2992), (-5792, 80, -919)), 4, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0213 : BasePool := (.leaf ⟨((1207,
    -5560, 1424), (3400, 1865, 4400), (-4624, -80, 3607)), 4, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0214 : BasePool := (.node gPool2p51_pool51Part0212
    gPool2p51_pool51Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0215 : BasePool := (.leaf ⟨((-65,
    -5680, 1460), (5120, -767, -2756), (2860, 1244, 4967)), 4, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0216 : BasePool := (.leaf ⟨((-2585, -2356,
    -4708), (-5260, 1375, 2200), (220, 5192, -2719)), 4, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0217 : BasePool := (.node gPool2p51_pool51Part0215
    gPool2p51_pool51Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0218 : BasePool := (.node gPool2p51_pool51Part0214
    gPool2p51_pool51Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0219 : BasePool := (.node gPool2p51_pool51Part0211
    gPool2p51_pool51Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0220 : BasePool := (.node gPool2p51_pool51Part0204
    gPool2p51_pool51Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0221 : BasePool := (.leaf ⟨((1825, -5548, 536), (1900,
    89,
    -5548), (5240, 1900, 1825)), 4, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0222 : BasePool := (.leaf ⟨((5185, -844, -2608), (-340,
    -5735, 1180), (-2720, -892, -5119)), 4, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0223 : BasePool := (.node gPool2p51_pool51Part0221
    gPool2p51_pool51Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0224 : BasePool := (.leaf ⟨((5065, 1160, -2720), (1480,
    -5665, 340), (-2560, -980, -5185)), 3, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0225 : BasePool := (.leaf ⟨((4505, -3196, -1972), (3140,
    4895, -760), (2060, -472, 5471)), 1, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0226 : BasePool := (.node gPool2p51_pool51Part0224
    gPool2p51_pool51Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0227 : BasePool := (.node gPool2p51_pool51Part0223
    gPool2p51_pool51Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0228 : BasePool := (.leaf ⟨((-4225, 964, 3952), (740,
    5785,
    -620), (-4000, 52, -4289)), 4, 5, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0229 : BasePool := (.leaf ⟨((3415, -2632, -3976), (3080,
    4951, -632), (3640, -1720, 4265)), 4, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0230 : BasePool := (.node gPool2p51_pool51Part0228
    gPool2p51_pool51Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0231 : BasePool := (.leaf ⟨((-5635, 782, -1426), (-1610,
    -1955, 5290), (230, 5474, 2093)), 1, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0232 : BasePool := (.leaf ⟨((-45, 1998, 5514), (5310,
    2355,
    -810), (-2490, 4986, -1827)), 0, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0233 : BasePool := (.node gPool2p51_pool51Part0231
    gPool2p51_pool51Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0234 : BasePool := (.node gPool2p51_pool51Part0230
    gPool2p51_pool51Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0235 : BasePool := (.node gPool2p51_pool51Part0227
    gPool2p51_pool51Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0236 : BasePool := (.leaf ⟨((-5015, 2992, -544), (80,
    -919,
    -5792), (-3040, -4960, 745)), 2, 5, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0237 : BasePool := (.leaf ⟨((-3161, -4540, 1948), (1852,
    1055, 5464), (-4580, 3560, 865)), 3, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0238 : BasePool := (.node gPool2p51_pool51Part0236
    gPool2p51_pool51Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0239 : BasePool := (.leaf ⟨((4007, 2980, -3076), (3460,
    -4735, -80), (-2524, -1760, -4993)), 3, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0240 : BasePool := (.leaf ⟨((353, -5660, -1496), (3740,
    -935, 4420), (-4504, -1220, 3553)), 4, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0241 : BasePool := (.node gPool2p51_pool51Part0239
    gPool2p51_pool51Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0242 : BasePool := (.node gPool2p51_pool51Part0238
    gPool2p51_pool51Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0243 : BasePool := (.leaf ⟨((2623, -2800, -4436), (320,
    -4865, 3260), (-5236, -1700, -2023)), 3, 2,
    12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0244 : BasePool := (.leaf ⟨((1895, -5540, -340), (4340,
    1255, 3740), (-3460, -1460, 4505)), 3, 0, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0245 : BasePool := (.node gPool2p51_pool51Part0243
    gPool2p51_pool51Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0246 : BasePool := (.leaf ⟨((-3545, -884, 4588), (340,
    5695,
    1360), (-4660, 1088, -3391)), 1, 5, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0247 : BasePool := (.leaf ⟨((-3455, -3260, -3440), (1636,
    3175, -4652), (4448, -3700, -961)), 1, 2, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0248 : BasePool := (.node gPool2p51_pool51Part0246
    gPool2p51_pool51Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0249 : BasePool := (.node gPool2p51_pool51Part0245
    gPool2p51_pool51Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0250 : BasePool := (.node gPool2p51_pool51Part0242
    gPool2p51_pool51Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0251 : BasePool := (.node gPool2p51_pool51Part0235
    gPool2p51_pool51Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0252 : BasePool := (.node gPool2p51_pool51Part0220
    gPool2p51_pool51Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0253 : BasePool := (.node gPool2p51_pool51Part0189
    gPool2p51_pool51Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0254 : BasePool := (.node gPool2p51_pool51Part0126
    gPool2p51_pool51Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0255 : BasePool := (.leaf ⟨((-4225, 740, -4000),
    (-964, -5785, -52), (-3952, 620, 4289)), 1, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0256 : BasePool := (.leaf ⟨((-1895, 4228, -3596), (3460,
    3871, 2728), (4340, -1240, -3745)), 1, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0257 : BasePool := (.node gPool2p51_pool51Part0255
    gPool2p51_pool51Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0258 : BasePool := (.leaf ⟨((-1025, 3740, 4400), (1276,
    4505, -3532), (-5632, 340, -1601)), 4, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0259 : BasePool := (.leaf ⟨((-4275, -1026, 3882), (450,
    -5757,
    -1026), (3990, -450, 4275)), 0, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0260 : BasePool := (.node gPool2p51_pool51Part0258
    gPool2p51_pool51Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0261 : BasePool := (.node gPool2p51_pool51Part0257
    gPool2p51_pool51Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0262 : BasePool := (.leaf ⟨((-289, 5780, -952), (2452,
    985, 5236), (5320, -140, -2465)), 1, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0263 : BasePool := (.leaf ⟨((-5273, -140, -2564), (-2380,
    2465,
    4760), (964, 5320, -2273)), 1, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0264 : BasePool := (.node gPool2p51_pool51Part0262
    gPool2p51_pool51Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0265 : BasePool := (.leaf ⟨((935, -4828, -3196), (5380,
    1921,
    -1328), (2140, -2720, 4735)), 1, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0266 : BasePool := (.leaf ⟨((4265, 1880, 3560), (-3560,
    4183, 2056),
    (-1880, -3656, 4183)), 1, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0267 : BasePool := (.node gPool2p51_pool51Part0265
    gPool2p51_pool51Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0268 : BasePool := (.node gPool2p51_pool51Part0264
    gPool2p51_pool51Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0269 : BasePool := (.node gPool2p51_pool51Part0261
    gPool2p51_pool51Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0270 : BasePool := (.leaf ⟨((3295, -2632, -4076),
    (-4760, -799, -3332), (940, 5180, -2585)), 3, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0271 : BasePool := (.leaf ⟨((1985, 4960, 2420), (4720,
    -193, -3476), (-2860, 3124, -4057)), 3, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0272 : BasePool := (.node gPool2p51_pool51Part0270
    gPool2p51_pool51Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0273 : BasePool := (.leaf ⟨((-1535, 5456, -1508),
    (-1760, 1025, 5500), (5380, 1892, 1369)), 3, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0274 : BasePool := (.leaf ⟨((3295, 3176, 3668), (-4760,
    2975, 1700), (-940, -3932, 4249)), 4, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0275 : BasePool := (.node gPool2p51_pool51Part0273
    gPool2p51_pool51Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0276 : BasePool := (.node gPool2p51_pool51Part0272
    gPool2p51_pool51Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0277 : BasePool := (.leaf ⟨((-3937, -2600,
    -3484), (-520, -4385, 3860), (-4316, 2900, 2713)), 3, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0278 : BasePool := (.leaf ⟨((935, 3196, -4828),
    (-4420, 3553, 1496), (3740, 3400, 2975)), 3, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0279 : BasePool := (.node gPool2p51_pool51Part0277
    gPool2p51_pool51Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0280 : BasePool := (.leaf ⟨((4097, -1904, 3740),
    (-2720, -5185, 340), (3196, -1972, -4505)), 3, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0281 : BasePool := (.leaf ⟨((5085, -2910, -270), (978,
    2205, -5346), (2754, 4590, 2397)), 0, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0282 : BasePool := (.node gPool2p51_pool51Part0280
    gPool2p51_pool51Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0283 : BasePool := (.node gPool2p51_pool51Part0279
    gPool2p51_pool51Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0284 : BasePool := (.node gPool2p51_pool51Part0276
    gPool2p51_pool51Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0285 : BasePool := (.node gPool2p51_pool51Part0269
    gPool2p51_pool51Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0286 : BasePool := (.leaf ⟨((1683, -5490, -1194), (-306,
    1155, -5742), (5610, 1710, 45)), 0, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0287 : BasePool := (.leaf ⟨((-765,
    5310, 2370), (2142, -1965, 5094), (5406, 1530, -1683)), 0, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0288 : BasePool := (.node gPool2p51_pool51Part0286
    gPool2p51_pool51Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0289 : BasePool := (.leaf ⟨((4275,
    3462, -2034), (2490, 45, 5310), (3150, -4734, -1437)), 0, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0290 : BasePool := (.leaf ⟨((2733, 5094,
    990), (4230, -2835, 2910), (3006, -642, -4995)), 0, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0291 : BasePool := (.node gPool2p51_pool51Part0289
    gPool2p51_pool51Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0292 : BasePool := (.node gPool2p51_pool51Part0288
    gPool2p51_pool51Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0293 : BasePool := (.leaf ⟨((3843, -4410, -426), (1926,
    1155, 5418), (-3990, -3690, 2205)), 0, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0294 : BasePool := (.leaf ⟨((1683, 5490, 1194), (306,
    1155,
    -5742), (-5610, 1710, 45)), 0, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0295 : BasePool := (.node gPool2p51_pool51Part0293
    gPool2p51_pool51Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0296 : BasePool := (.leaf ⟨((-4275, 4014, -102), (450,
    627,
    5814), (3990, 4230, -765)), 0, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0297 : BasePool := (.leaf ⟨((-2835,
    210, -5130), (-3570, 4131, 2142), (3690, 4158, -1869)), 0, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0298 : BasePool := (.node gPool2p51_pool51Part0296
    gPool2p51_pool51Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0299 : BasePool := (.node gPool2p51_pool51Part0295
    gPool2p51_pool51Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0300 : BasePool := (.node gPool2p51_pool51Part0292
    gPool2p51_pool51Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0301 : BasePool := (.leaf ⟨((-45, -1998, 5514), (-5310,
    2355, 810), (-2490, -4986, -1827)), 0, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0302 : BasePool := (.leaf ⟨((-3241, 3512, 3400), (-2680,
    2135, -4760), (-4088, -4184, 425)), 2, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0303 : BasePool := (.node gPool2p51_pool51Part0301
    gPool2p51_pool51Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0304 : BasePool := (.leaf ⟨((-793, -3124, 4900), (-1876,
    -4543, -3200), (5500, -2000, -385)), 2, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0305 : BasePool := (.leaf ⟨((-2201, -4700, 2732), (-3868,
    3425, 2776), (-3820, -760, -4385)), 2, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0306 : BasePool := (.node gPool2p51_pool51Part0304
    gPool2p51_pool51Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0307 : BasePool := (.node gPool2p51_pool51Part0303
    gPool2p51_pool51Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0308 : BasePool := (.leaf ⟨((-4505, -3140, 2060), (3196,
    -4895, -472), (1972, 760, 5471)), 2, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0309 : BasePool := (.leaf ⟨((2945, -4060, 3040), (4604,
    665,
    -3572), (2128, 4180, 3521)), 2, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0310 : BasePool := (.node gPool2p51_pool51Part0308
    gPool2p51_pool51Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0311 : BasePool := (.leaf ⟨((-3295, -4840, 340), (3608,
    -2719, -3740), (3244, -1892, 4505)), 2, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0312 : BasePool := (.leaf ⟨((-2849, 5032, 980), (5000,
    2975,
    -740), (-1132, 476, -5735)), 2, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0313 : BasePool := (.node gPool2p51_pool51Part0311
    gPool2p51_pool51Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0314 : BasePool := (.node gPool2p51_pool51Part0310
    gPool2p51_pool51Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0315 : BasePool := (.node gPool2p51_pool51Part0307
    gPool2p51_pool51Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0316 : BasePool := (.node gPool2p51_pool51Part0300
    gPool2p51_pool51Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0317 : BasePool := (.node gPool2p51_pool51Part0285
    gPool2p51_pool51Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0318 : BasePool := (.leaf ⟨((-4169, 2992, 2840), (1040,
    -3145, 4840), (3992, 3944,
    1705)), 2, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0319 : BasePool := (.leaf ⟨((-4151, 2368, -3400), (-3200,
    1225, 4760), (2632, 5224, 425)),
    2, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0320 : BasePool := (.node gPool2p51_pool51Part0318
    gPool2p51_pool51Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0321 : BasePool := (.leaf ⟨((833, -5644, 1360), (-4844,
    -1433, -2980), (3200, -700,
    -4865)), 2, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0322 : BasePool := (.leaf ⟨((1535, -4480, 3460), (3248,
    -2239, -4340), (4636, 3052,
    1895)), 2, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0323 : BasePool := (.node gPool2p51_pool51Part0321
    gPool2p51_pool51Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0324 : BasePool := (.node gPool2p51_pool51Part0320
    gPool2p51_pool51Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0325 : BasePool := (.leaf ⟨((-425, 5800, -760), (-1768,
    599,
    5560), (5576,
    632, 1705)), 2, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0326 : BasePool := (.leaf ⟨((-2975, 3400, 3740), (-952,
    -4639, 3460), (4964, 1148,
    2905)), 2, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0327 : BasePool := (.node gPool2p51_pool51Part0325
    gPool2p51_pool51Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0328 : BasePool := (.leaf ⟨((3175, 4828, 1004), (4100,
    -1921, -3728), (-2740,
    2720, -4415)), 2, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0329 : BasePool := (.leaf ⟨((415, 5848, 164), (1880,
    -289,
    5548), (5540, -340,
    -1895)), 2, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0330 : BasePool := (.node gPool2p51_pool51Part0328
    gPool2p51_pool51Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0331 : BasePool := (.node gPool2p51_pool51Part0327
    gPool2p51_pool51Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0332 : BasePool := (.node gPool2p51_pool51Part0324
    gPool2p51_pool51Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0333 : BasePool := (.leaf ⟨((-935, -5660, 1220), (-3740,
    -353,
    -4504), (4420, -1496, -3553)), 2, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0334 : BasePool := (.leaf ⟨((-745, 5792, 544), (-4960,
    -919,
    2992),
    (3040, -80, 5015)), 2, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0335 : BasePool := (.node gPool2p51_pool51Part0333
    gPool2p51_pool51Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0336 : BasePool := (.leaf ⟨((1985, 5120, -2060), (-1040,
    2497, 5204),
    (5420, -1396, 1753)), 2, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0337 : BasePool := (.leaf ⟨((4385, -3820, 760), (1900,
    3097,
    4604), (-3400,
    -3196, 3553)), 2, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0338 : BasePool := (.node gPool2p51_pool51Part0336
    gPool2p51_pool51Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0339 : BasePool := (.node gPool2p51_pool51Part0335
    gPool2p51_pool51Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0340 : BasePool := (.leaf ⟨((-2335, -5176, 1468), (5240,
    -1825,
    1900), (-1220, 2068, 5351)), 2, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0341 : BasePool := (.leaf ⟨((-1535, -1820, 5360), (-3460,
    4697, 604),
    (-4480, -3004, -2303)), 2, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0342 : BasePool := (.node gPool2p51_pool51Part0340
    gPool2p51_pool51Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0343 : BasePool := (.leaf ⟨((-3295, 4840, -340), (-3608,
    -2719,
    -3740), (-3244, -1892, 4505)), 3, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0344 : BasePool := (.leaf ⟨((-2431, 2992, -4420), (-5120,
    65, 2860),
    (1508, 5044, 2585)), 3, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0345 : BasePool := (.node gPool2p51_pool51Part0343
    gPool2p51_pool51Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0346 : BasePool := (.node gPool2p51_pool51Part0342
    gPool2p51_pool51Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0347 : BasePool := (.node gPool2p51_pool51Part0339
    gPool2p51_pool51Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0348 : BasePool := (.node gPool2p51_pool51Part0332
    gPool2p51_pool51Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0349 : BasePool := (.leaf ⟨((-935, 3020,
    -4940), (-1292, 4769, 3160), (5644, 1592, -95)), 3, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0350 : BasePool := (.leaf ⟨((-5209, 1540, -2212),
    (-1988, 1055, 5416), (1820, 5560, -415)), 3, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0351 : BasePool := (.node gPool2p51_pool51Part0349
    gPool2p51_pool51Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0352 : BasePool := (.leaf ⟨((4135, -2860, -3020),
    (-4084, -1985, -3712), (788, 4720, -3391)), 3, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0353 : BasePool := (.leaf ⟨((1367, 5320, -2056),
    (-5000, 2135, 2200), (2744, 1240, 5033)), 3, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0354 : BasePool := (.node gPool2p51_pool51Part0352
    gPool2p51_pool51Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0355 : BasePool := (.node gPool2p51_pool51Part0351
    gPool2p51_pool51Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0356 : BasePool := (.leaf ⟨((-3895, 2560,
    3560), (704, 5065, -2872), (-4328, -1480, -3671)), 3, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0357 : BasePool := (.leaf ⟨((2377, 5240, -1136),
    (-5000, 2615, 1600), (1936, 320, 5527)), 3, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0358 : BasePool := (.node gPool2p51_pool51Part0356
    gPool2p51_pool51Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0359 : BasePool := (.leaf ⟨((799, 4760, -3332),
    (-5768, 1055, 124), (700, 3260, 4825)), 3, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0360 : BasePool := (.leaf ⟨((-1753, 100, -5596), (5540,
    865, -1720), (796, -5800, -353)), 3, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0361 : BasePool := (.node gPool2p51_pool51Part0359
    gPool2p51_pool51Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0362 : BasePool := (.node gPool2p51_pool51Part0358
    gPool2p51_pool51Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0363 : BasePool := (.node gPool2p51_pool51Part0355
    gPool2p51_pool51Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0364 : BasePool := (.leaf ⟨((2399, 4660,
    -2632), (-5068, 2905, 524), (1720, 2060, 5215)), 3, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0365 : BasePool := (.leaf ⟨((425, -5240, 2600),
    (-5576, 425, 1768), (-1768, -2600, -4951)), 3, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0366 : BasePool := (.node gPool2p51_pool51Part0364
    gPool2p51_pool51Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0367 : BasePool := (.leaf ⟨((1375, -2200,
    5260), (5192, 2719, -220), (-2356, 4708, 2585)), 3, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0368 : BasePool := (.leaf ⟨((-793, 3124, -4900),
    (1876, -4543, -3200), (-5500, -2000, -385)), 3, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0369 : BasePool := (.node gPool2p51_pool51Part0367
    gPool2p51_pool51Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0370 : BasePool := (.node gPool2p51_pool51Part0366
    gPool2p51_pool51Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0371 : BasePool := (.leaf ⟨((1921,
    -4828, -2720), (4100, 3175, -2740), (3728, -1004, 4415)), 3, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0372 : BasePool := (.leaf ⟨((511, 5252,
    2560), (1820, -2585, 4940), (5552, 364, -1855)), 3, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0373 : BasePool := (.node gPool2p51_pool51Part0371
    gPool2p51_pool51Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0374 : BasePool := (.leaf ⟨((4063, -1684,
    3880), (2516, 5287, -340), (-3400, 1900, 4385)), 3, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0375 : BasePool := (.leaf ⟨((4895, -2936, -1348),
    (-760, -3425, 4700), (-3140, -3748, -3239)), 3, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0376 : BasePool := (.node gPool2p51_pool51Part0374
    gPool2p51_pool51Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0377 : BasePool := (.node gPool2p51_pool51Part0373
    gPool2p51_pool51Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0378 : BasePool := (.node gPool2p51_pool51Part0370
    gPool2p51_pool51Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0379 : BasePool := (.node gPool2p51_pool51Part0363
    gPool2p51_pool51Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0380 : BasePool := (.node gPool2p51_pool51Part0348
    gPool2p51_pool51Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0381 : BasePool := (.node gPool2p51_pool51Part0317
    gPool2p51_pool51Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0382 : BasePool := (.leaf ⟨((-2665, -5120, 1040), (5120,
    -2327, 1664), (-1040, 1664, 5527)), 3, 5,
    6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0383 : BasePool := (.leaf ⟨((-4135, -4100, -700), (3740,
    -4097, 1904), (-1820, 896, 5503)), 3, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0384 : BasePool := (.node gPool2p51_pool51Part0382
    gPool2p51_pool51Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0385 : BasePool := (.leaf ⟨((-2585, -4708, 2356), (220,
    -2719, -5192), (5260, -2200, 1375)), 3, 5, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0386 : BasePool := (.leaf ⟨((-2585, -5260, 220), (3860,
    -1727, 4064), (-3580, 1936, 4223)), 3, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0387 : BasePool := (.node gPool2p51_pool51Part0385
    gPool2p51_pool51Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0388 : BasePool := (.node gPool2p51_pool51Part0384
    gPool2p51_pool51Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0389 : BasePool := (.leaf ⟨((1985, 3712, -4084), (4720,
    -3391, -788), (-2860, -3020, -4135)), 3, 5,
    15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0390 : BasePool := (.leaf ⟨((5185, 80, 2740), (-2720,
    -577,
    5164), (340, -5836, -473)), 3, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0391 : BasePool := (.node gPool2p51_pool51Part0389
    gPool2p51_pool51Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0392 : BasePool := (.leaf ⟨((-745, -5408, 2144), (3040,
    1481, 4792), (-4960, 1720, 2615)), 3, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0393 : BasePool := (.leaf ⟨((-3785, 536, -4448), (3560,
    3895, -2560), (2720, -4352, -2839)), 3, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0394 : BasePool := (.node gPool2p51_pool51Part0392
    gPool2p51_pool51Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0395 : BasePool := (.node gPool2p51_pool51Part0391
    gPool2p51_pool51Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0396 : BasePool := (.node gPool2p51_pool51Part0388
    gPool2p51_pool51Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0397 : BasePool := (.leaf ⟨((1055, -392, 5756), (5560,
    1631,
    -908), (-1540, 5620, 665)), 3,
    6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0398 : BasePool := (.leaf ⟨((-1255, 5716, -388), (1460,
    -65,
    -5680), (-5540, -1312, -1409)), 3, 6, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0399 : BasePool := (.node gPool2p51_pool51Part0397
    gPool2p51_pool51Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0400 : BasePool := (.leaf ⟨((-1825, -1900, -5240),
    (-2900,
    -4385, 2600), (-4760, 3400, 425)), 2, 0,
    7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0401 : BasePool := (.leaf ⟨((-3679, -1972, 4120), (1460,
    4505, 3460), (-4328, 3196, -2335)), 2, 1, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0402 : BasePool := (.node gPool2p51_pool51Part0400
    gPool2p51_pool51Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0403 : BasePool := (.node gPool2p51_pool51Part0399
    gPool2p51_pool51Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0404 : BasePool := (.leaf ⟨((-5849, 268, -340), (340,
    5695,
    -1360), (268, -1376, -5695)), 2,
    1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0405 : BasePool := (.leaf ⟨((2023, 2380, 4964), (-5420,
    -65,
    2240), (964, -5360, 2177)), 2, 2, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0406 : BasePool := (.node gPool2p51_pool51Part0404
    gPool2p51_pool51Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0407 : BasePool := (.leaf ⟨((-1367, 3944, 4120), (-4456,
    -3383, 1760), (3560, -2720, 3785)), 3, 1,
    3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0408 : BasePool := (.leaf ⟨((4279, -2128, 3400), (-2800,
    1975, 4760), (-2872, -5096, 425)), 3, 1, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0409 : BasePool := (.node gPool2p51_pool51Part0407
    gPool2p51_pool51Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0410 : BasePool := (.node gPool2p51_pool51Part0406
    gPool2p51_pool51Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0411 : BasePool := (.node gPool2p51_pool51Part0403
    gPool2p51_pool51Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0412 : BasePool := (.node gPool2p51_pool51Part0396
    gPool2p51_pool51Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0413 : BasePool := (.leaf ⟨((2303, -4496, -2980), (-1504,
    -3647, 4340),
    (-5180, -940, -2585)), 3, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0414 : BasePool := (.leaf ⟨((-679, -3260, -4828), (-5572,
    -1055, 1496),
    (-1700, 4760, -2975)), 3, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0415 : BasePool := (.node gPool2p51_pool51Part0413
    gPool2p51_pool51Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0416 : BasePool := (.leaf ⟨((191, -2060, -5488), (5012,
    2905, -916),
    (3040, -4660, 1855)), 3, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0417 : BasePool := (.leaf ⟨((5695, 884, -1088), (-340,
    -3545, -4660), (-1360,
    4588, -3391)), 3, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0418 : BasePool := (.node gPool2p51_pool51Part0416
    gPool2p51_pool51Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0419 : BasePool := (.node gPool2p51_pool51Part0415
    gPool2p51_pool51Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0420 : BasePool := (.leaf ⟨((-2177, 2240, -4964), (-5360,
    65,
    2380), (964, 5420, 2023)), 3, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0421 : BasePool := (.leaf ⟨((865, -3400, -4700), (5800,
    425,
    760),
    (-100, -4760, 3425)), 3, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0422 : BasePool := (.node gPool2p51_pool51Part0420
    gPool2p51_pool51Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0423 : BasePool := (.leaf ⟨((-1485, 3570, -4410), (-3234,
    3213,
    3690), (4662, 3366, 1155)), 0, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0424 : BasePool := (.leaf ⟨((5695, 340, -1360), (-940,
    -3295, -4760),
    (-1040, 4840, -3145)), 2, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0425 : BasePool := (.node gPool2p51_pool51Part0423
    gPool2p51_pool51Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0426 : BasePool := (.node gPool2p51_pool51Part0422
    gPool2p51_pool51Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0427 : BasePool := (.node gPool2p51_pool51Part0419
    gPool2p51_pool51Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0428 : BasePool := (.leaf ⟨((385, -3460, 4720),
    (4900, 2777, 1636), (-3200, 3836, 3073)), 3, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0429 : BasePool := (.leaf ⟨((-5569, 908, 1600), (340,
    -4505, 3740), (1808, 3644, 4225)), 2, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0430 : BasePool := (.node gPool2p51_pool51Part0428
    gPool2p51_pool51Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0431 : BasePool := (.leaf ⟨((-5785, 52, -964), (-620,
    4289, 3952), (740, 4000, -4225)), 3, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0432 : BasePool := (.leaf ⟨((1251, 3570, -4482), (5730,
    -765,
    990), (18, -4590, -3651)), 0, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0433 : BasePool := (.node gPool2p51_pool51Part0431
    gPool2p51_pool51Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0434 : BasePool := (.node gPool2p51_pool51Part0430
    gPool2p51_pool51Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0435 : BasePool := (.leaf ⟨((2355, 1998, -4986), (-5310,
    45, -2490), (-810, 5514, 1827)), 0, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0436 : BasePool := (.leaf ⟨((-1865, -4400, -3400), (-80,
    3607,
    -4624), (5560, -1424, -1207)), 2, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0437 : BasePool := (.node gPool2p51_pool51Part0435
    gPool2p51_pool51Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0438 : BasePool := (.leaf ⟨((765, 102, 5814), (1530,
    -5661,
    -102), (5610, 1530, -765)), 0, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0439 : BasePool := (.leaf ⟨((2465, -5320, -140), (4760,
    2135, 2680),
    (-2380, -1240, 5215)), 2, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0440 : BasePool := (.node gPool2p51_pool51Part0438
    gPool2p51_pool51Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0441 : BasePool := (.node gPool2p51_pool51Part0437
    gPool2p51_pool51Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0442 : BasePool := (.node gPool2p51_pool51Part0434
    gPool2p51_pool51Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0443 : BasePool := (.node gPool2p51_pool51Part0427
    gPool2p51_pool51Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0444 : BasePool := (.node gPool2p51_pool51Part0412
    gPool2p51_pool51Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0445 : BasePool := (.leaf ⟨((-2637,
    3570, 3834), (4434, -765, 3762), (2790, 4590, -2355)), 0, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0446 : BasePool := (.leaf ⟨((5085, 2910,
    270), (-978, 2205, -5346), (-2754, 4590, 2397)), 0, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0447 : BasePool := (.node gPool2p51_pool51Part0445
    gPool2p51_pool51Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0448 : BasePool := (.leaf ⟨((3219, -4410,
    -2142), (4410, 1485, 3570), (-2142, -3570, 4131)), 0, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0449 : BasePool := (.leaf ⟨((-2945, 4960, -1060),
    (1424, 1985, 5332), (4868, 2420, -2201)), 2, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0450 : BasePool := (.node gPool2p51_pool51Part0448
    gPool2p51_pool51Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0451 : BasePool := (.node gPool2p51_pool51Part0447
    gPool2p51_pool51Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0452 : BasePool := (.leaf ⟨((-2249,
    -5120, -1768), (2432, -2665, 4624), (-4840, 1040, 3145)), 2, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0453 : BasePool := (.leaf ⟨((2881, 3820,
    3392), (-5108, 2215, 1844), (-80, -3860, 4415)), 2, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0454 : BasePool := (.node gPool2p51_pool51Part0452
    gPool2p51_pool51Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0455 : BasePool := (.leaf ⟨((-65, 5716,
    -1312), (1460, -1255, -5540), (-5680, -388, -1409)), 2, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0456 : BasePool := (.leaf ⟨((985, 2452,
    -5236), (5780, -289, 952), (140, -5320, -2465)), 2, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0457 : BasePool := (.node gPool2p51_pool51Part0455
    gPool2p51_pool51Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0458 : BasePool := (.node gPool2p51_pool51Part0454
    gPool2p51_pool51Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0459 : BasePool := (.node gPool2p51_pool51Part0451
    gPool2p51_pool51Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0460 : BasePool := (.leaf ⟨((-4415, -3860, 80), (-2740,
    3047, -4196), (2720, -3196, -4097)), 2, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0461 : BasePool := (.leaf ⟨((-1535, -3248, -4636), (4480,
    2239, -3052), (3460, -4340, 1895)), 2, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0462 : BasePool := (.node gPool2p51_pool51Part0460
    gPool2p51_pool51Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0463 : BasePool := (.leaf ⟨((5015, -2896, 928), (1360,
    535,
    -5680), (2720, 5072, 1129)), 2, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0464 : BasePool := (.leaf ⟨((-425, -760, 5800), (-136,
    5815,
    752), (-5848, -80, -439)), 3, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0465 : BasePool := (.node gPool2p51_pool51Part0463
    gPool2p51_pool51Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0466 : BasePool := (.node gPool2p51_pool51Part0462
    gPool2p51_pool51Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0467 : BasePool := (.leaf ⟨((-4505, 3140, -2060), (-3196,
    -4895, -472), (-1972, 760, 5471)), 3, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0468 : BasePool := (.leaf ⟨((985, -3820, -4340), (-140,
    -4417, 3856), (-5780, -544, -833)), 3, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0469 : BasePool := (.node gPool2p51_pool51Part0467
    gPool2p51_pool51Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0470 : BasePool := (.leaf ⟨((-4415, 3860, -80), (2740,
    3047,
    -4196), (-2720, -3196, -4097)), 3, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0471 : BasePool := (.leaf ⟨((5015, 2896, -928), (-1360,
    535,
    -5680), (-2720, 5072, 1129)), 3, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0472 : BasePool := (.node gPool2p51_pool51Part0470
    gPool2p51_pool51Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0473 : BasePool := (.node gPool2p51_pool51Part0469
    gPool2p51_pool51Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0474 : BasePool := (.node gPool2p51_pool51Part0466
    gPool2p51_pool51Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0475 : BasePool := (.node gPool2p51_pool51Part0459
    gPool2p51_pool51Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0476 : BasePool := (.leaf ⟨((-385, -5840, 380), (5600,
    -257,
    1724), (-1700, 476,
    5593)), 3, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0477 : BasePool := (.leaf ⟨((3967, -2720, 3356), (-2320,
    -5185, -1460), (3644, -340,
    -4583)), 2, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0478 : BasePool := (.node gPool2p51_pool51Part0476
    gPool2p51_pool51Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0479 : BasePool := (.leaf ⟨((2135, -4760, -2680), (-2200,
    -3383, 4256), (-5000,
    -544, -3017)), 3, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0480 : BasePool := (.leaf ⟨((765, -102, -5814), (-1530,
    -5661, -102), (-5610, 1530,
    -765)), 0, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0481 : BasePool := (.node gPool2p51_pool51Part0479
    gPool2p51_pool51Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0482 : BasePool := (.node gPool2p51_pool51Part0478
    gPool2p51_pool51Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0483 : BasePool := (.leaf ⟨((2835, -5094, 642), (-4230,
    -2733, -3006),
    (2910, 990, -4995)), 0, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0484 : BasePool := (.leaf ⟨((-3895, -2560, -3560), (-704,
    5065, -2872),
    (4328, -1480, -3671)), 2, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0485 : BasePool := (.node gPool2p51_pool51Part0483
    gPool2p51_pool51Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0486 : BasePool := (.leaf ⟨((2615, -4960, 1720), (-4000,
    -3127,
    -2936), (3400, 136, -4777)), 2, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0487 : BasePool := (.leaf ⟨((-745, 5408, -2144), (-3040,
    1481, 4792),
    (4960, 1720, 2615)), 2, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0488 : BasePool := (.node gPool2p51_pool51Part0486
    gPool2p51_pool51Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0489 : BasePool := (.node gPool2p51_pool51Part0485
    gPool2p51_pool51Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0490 : BasePool := (.node gPool2p51_pool51Part0482
    gPool2p51_pool51Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0491 : BasePool := (.leaf ⟨((4505, -1972, 3196),
    (1460, -3679, -4328), (3460, 4120, -2335)), 2, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0492 : BasePool := (.leaf ⟨((-1255, -5716, 388),
    (-1460, -65, -5680), (5540, -1312, -1409)), 2, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0493 : BasePool := (.node gPool2p51_pool51Part0491
    gPool2p51_pool51Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0494 : BasePool := (.leaf ⟨((1055, 392,
    -5756), (-5560, 1631, -908), (1540, 5620, 665)), 2, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0495 : BasePool := (.leaf ⟨((-935, 5660, -1220),
    (3740, -353, -4504), (-4420, -1496, -3553)), 3, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0496 : BasePool := (.node gPool2p51_pool51Part0494
    gPool2p51_pool51Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0497 : BasePool := (.node gPool2p51_pool51Part0493
    gPool2p51_pool51Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0498 : BasePool := (.leaf ⟨((-5715,
    -270, -1290), (270, 5379, -2322), (1290, -2322, -5229)), 0, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0499 : BasePool := (.leaf ⟨((-1535, 1820,
    -5360), (3460, 4697, 604), (4480, -3004, -2303)), 3, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0500 : BasePool := (.node gPool2p51_pool51Part0498
    gPool2p51_pool51Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0501 : BasePool := (.leaf ⟨((-1535, 4576,
    3332), (-5360, -65, -2380), (-1820, -3668, 4199)), 2, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0502 : BasePool := (.leaf ⟨((-985, 4540, -3580),
    (-5764, -1055, 248), (-452, 3560, 4639)), 3, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0503 : BasePool := (.node gPool2p51_pool51Part0501
    gPool2p51_pool51Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0504 : BasePool := (.node gPool2p51_pool51Part0500
    gPool2p51_pool51Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0505 : BasePool := (.node gPool2p51_pool51Part0497
    gPool2p51_pool51Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0506 : BasePool := (.node gPool2p51_pool51Part0490
    gPool2p51_pool51Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0507 : BasePool := (.node gPool2p51_pool51Part0475
    gPool2p51_pool51Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0508 : BasePool := (.node gPool2p51_pool51Part0444
    gPool2p51_pool51Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0509 : BasePool := (.node gPool2p51_pool51Part0381
    gPool2p51_pool51Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p51_pool51Part0510 : BasePool := (.node gPool2p51_pool51Part0254
    gPool2p51_pool51Part0509)

/-- Generated certificate root. -/
noncomputable def pool51 : BasePool := gPool2p51_pool51Part0510

theorem pool51_ok : poolValid 17 23 dirs17 dirs23 pool51 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
