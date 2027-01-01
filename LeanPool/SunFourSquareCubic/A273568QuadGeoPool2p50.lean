/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p50 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool50` for the quad geo pool2p50 case. -/
noncomputable abbrev gPool2p50_pool50Part0000 : BasePool := (.leaf ⟨((415, 5560, 1820), (-3640,
    -1183, 4444), (4580, -1444, 3367)), 2, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0001 : BasePool := (.leaf ⟨((-4385, -3308, -2056),
    (-1580,
    -1319, 5492), (-3560, 4660, 95)), 2, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0002 : BasePool := (.node gPool2p50_pool50Part0000
    gPool2p50_pool50Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0003 : BasePool := (.leaf ⟨((2137, 4916, 2380), (-3316,
    -863, 4760), (4340, -3080, 2465)), 3, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0004 : BasePool := (.leaf ⟨((353, 4504, 3740), (-1496,
    -3553,
    4420), (5660, -1220, 935)), 3, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0005 : BasePool := (.node gPool2p50_pool50Part0003
    gPool2p50_pool50Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0006 : BasePool := (.node gPool2p50_pool50Part0002
    gPool2p50_pool50Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0007 : BasePool := (.leaf ⟨((4841, 1888, 2720), (2720,
    -5015, -1360), (1888, 2384, -5015)), 3, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0008 : BasePool := (.leaf ⟨((3367, -4444, -1820), (1444,
    -1183, 5560), (-4580, -3640, 415)), 3, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0009 : BasePool := (.node gPool2p50_pool50Part0007
    gPool2p50_pool50Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0010 : BasePool := (.leaf ⟨((-1057, -1976, 5420),
    (3976, 3743, 2140), (-4180, 4060, 665)), 3, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0011 : BasePool := (.leaf ⟨((-1111, 3400, -4648), (-5752,
    -425, 1064), (280, 4760, 3415)), 3, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0012 : BasePool := (.node gPool2p50_pool50Part0010
    gPool2p50_pool50Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0013 : BasePool := (.node gPool2p50_pool50Part0009
    gPool2p50_pool50Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0014 : BasePool := (.node gPool2p50_pool50Part0006
    gPool2p50_pool50Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0015 : BasePool := (.leaf ⟨((1375, -5260,
    2200), (-2356, -2585, -4708), (5192, 220, -2719)), 3, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0016 : BasePool := (.leaf ⟨((-5527, -1040,
    1664), (-1040, -2665, -5120), (1664, -5120, 2327)), 3, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0017 : BasePool := (.node gPool2p50_pool50Part0015
    gPool2p50_pool50Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0018 : BasePool := (.leaf ⟨((-89, 380,
    -5852), (-5852, -385, 64), (-380, 5840, 385)), 3, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0019 : BasePool := (.leaf ⟨((1207, -5560, -1424),
    (3400, 1865, -4400), (4624, 80, 3607)), 3, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0020 : BasePool := (.node gPool2p50_pool50Part0018
    gPool2p50_pool50Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0021 : BasePool := (.node gPool2p50_pool50Part0017
    gPool2p50_pool50Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0022 : BasePool := (.leaf ⟨((-1111, 4648,
    -3400), (280, -3415, -4760), (-5752, -1064, 425)), 3, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0023 : BasePool := (.leaf ⟨((-599, -1768, 5560),
    (5800, 425, 760), (-632, 5576, 1705)), 3, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0024 : BasePool := (.node gPool2p50_pool50Part0022
    gPool2p50_pool50Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0025 : BasePool := (.leaf ⟨((2359, -3712, 3880),
    (-3200, -4375, -2240), (4312, -1216, -3785)), 3, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0026 : BasePool := (.leaf ⟨((-5225, -544, 2608),
    (1760, -5015, 2480), (2000, 2992, 4631)), 3, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0027 : BasePool := (.node gPool2p50_pool50Part0025
    gPool2p50_pool50Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0028 : BasePool := (.node gPool2p50_pool50Part0024
    gPool2p50_pool50Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0029 : BasePool := (.node gPool2p50_pool50Part0021
    gPool2p50_pool50Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0030 : BasePool := (.node gPool2p50_pool50Part0014
    gPool2p50_pool50Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0031 : BasePool := (.leaf ⟨((-4385, -3400, 1900), (-760,
    3553, 4604), (-3820, 3196, -3097)), 3, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0032 : BasePool := (.leaf ⟨((2615, -2936, 4352), (1160,
    5065, 2720), (-5120, -352, 2839)), 3, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0033 : BasePool := (.node gPool2p50_pool50Part0031
    gPool2p50_pool50Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0034 : BasePool := (.leaf ⟨((-1865, -5560, -80), (-3400,
    1207, -4624), (4400, -1424, -3607)), 3, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0035 : BasePool := (.leaf ⟨((-935, -5644, -1292), (4940,
    -95, -3160), (3020, -1592, 4769)), 3, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0036 : BasePool := (.node gPool2p50_pool50Part0034
    gPool2p50_pool50Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0037 : BasePool := (.node gPool2p50_pool50Part0033
    gPool2p50_pool50Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0038 : BasePool := (.leaf ⟨((5375, 784, -2212), (-2240,
    65,
    -5420), (-700, 5812, 359)), 3, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0039 : BasePool := (.leaf ⟨((-3815, -4180, 1540), (2420,
    -3647, -3904), (3740, -1904, 4097)), 3, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0040 : BasePool := (.node gPool2p50_pool50Part0038
    gPool2p50_pool50Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0041 : BasePool := (.leaf ⟨((5695, 1088, -884), (1360,
    -3391, 4588), (340, -4660, -3545)), 3, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0042 : BasePool := (.leaf ⟨((-1367, 3944, -4120), (-4456,
    -3383, -1760), (-3560, 2720, 3785)), 4, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0043 : BasePool := (.node gPool2p50_pool50Part0041
    gPool2p50_pool50Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0044 : BasePool := (.node gPool2p50_pool50Part0040
    gPool2p50_pool50Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0045 : BasePool := (.node gPool2p50_pool50Part0037
    gPool2p50_pool50Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0046 : BasePool := (.leaf ⟨((3545, 4660, 340), (4588,
    -3391,
    -1360), (-884, 1088, -5695)),
    4, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0047 : BasePool := (.leaf ⟨((-4375, -3200, -2240),
    (-3712,
    2359, 3880), (-1216, 4312, -3785)), 4,
    1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0048 : BasePool := (.node gPool2p50_pool50Part0046
    gPool2p50_pool50Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0049 : BasePool := (.leaf ⟨((-415, -1820, 5560), (2212,
    -5209, -1540), (5416, 1988, 1055)), 4,
    1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0050 : BasePool := (.leaf ⟨((2303, 3004, 4480), (604,
    4697,
    -3460), (-5360, 1820, 1535)), 4, 1, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0051 : BasePool := (.node gPool2p50_pool50Part0049
    gPool2p50_pool50Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0052 : BasePool := (.node gPool2p50_pool50Part0048
    gPool2p50_pool50Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0053 : BasePool := (.leaf ⟨((-5633, -1540, -544), (740,
    -665, -5780), (1456, -5620, 833)),
    4, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0054 : BasePool := (.leaf ⟨((-1225, -4760, -3200), (3736,
    -3145, 3248), (-4352, -1360, 3689)), 4,
    2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0055 : BasePool := (.node gPool2p50_pool50Part0053
    gPool2p50_pool50Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0056 : BasePool := (.leaf ⟨((257, -5600, -1724), (5840,
    385,
    -380), (476, -1700, 5593)), 4, 2,
    8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0057 : BasePool := (.leaf ⟨((-535, -3440, 4720), (-4624,
    3145, 1768), (-3568, -3560, -2999)), 4, 2, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0058 : BasePool := (.node gPool2p50_pool50Part0056
    gPool2p50_pool50Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0059 : BasePool := (.node gPool2p50_pool50Part0055
    gPool2p50_pool50Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0060 : BasePool := (.node gPool2p50_pool50Part0052
    gPool2p50_pool50Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0061 : BasePool := (.node gPool2p50_pool50Part0045
    gPool2p50_pool50Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0062 : BasePool := (.node gPool2p50_pool50Part0030
    gPool2p50_pool50Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0063 : BasePool := (.leaf ⟨((-3545, -3460, 3140), (2524,
    -4735,
    -2368), (3932, -80, 4351)), 4, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0064 : BasePool := (.leaf ⟨((-2975, 3740, -3400), (-3556,
    1255, 4492),
    (3592, 4340, 1631)), 4, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0065 : BasePool := (.node gPool2p50_pool50Part0063
    gPool2p50_pool50Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0066 : BasePool := (.leaf ⟨((-3743, -4060, 1976), (-2140,
    -665,
    -5420), (3976, -4180, -1057)), 4, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0067 : BasePool := (.leaf ⟨((2497, -5296, -340), (-704,
    -703, 5780),
    (-5260, -2420, -935)), 4, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0068 : BasePool := (.node gPool2p50_pool50Part0066
    gPool2p50_pool50Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0069 : BasePool := (.node gPool2p50_pool50Part0065
    gPool2p50_pool50Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0070 : BasePool := (.leaf ⟨((-3905, 4340, 560), (3052,
    3239,
    -3820), (-3136, -2252, -4415)), 4, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0071 : BasePool := (.leaf ⟨((-1847, -3304, -4480),
    (-5096,
    2903,
    -40), (2240, 3880, -3785)), 4, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0072 : BasePool := (.node gPool2p50_pool50Part0070
    gPool2p50_pool50Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0073 : BasePool := (.leaf ⟨((-2137, 3316, -4340), (-4916,
    863,
    3080), (2380, 4760, 2465)), 4, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0074 : BasePool := (.leaf ⟨((935, 4420, -3740), (1220,
    3553,
    4504),
    (5660, -1496, -353)), 4, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0075 : BasePool := (.node gPool2p50_pool50Part0073
    gPool2p50_pool50Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0076 : BasePool := (.node gPool2p50_pool50Part0072
    gPool2p50_pool50Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0077 : BasePool := (.node gPool2p50_pool50Part0069
    gPool2p50_pool50Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0078 : BasePool := (.leaf ⟨((-4385, -3400, -1900),
    (-3880, 4063, 1684), (340, 2516, -5287)), 4, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0079 : BasePool := (.leaf ⟨((-3905, -3052, -3136), (4340,
    -3239, -2252), (-560, -3820, 4415)), 4, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0080 : BasePool := (.node gPool2p50_pool50Part0078
    gPool2p50_pool50Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0081 : BasePool := (.leaf ⟨((-5065, -2936, 352),
    (1160, -2615, -5120), (2720, -4352, 2839)), 4, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0082 : BasePool := (.leaf ⟨((-1255, 5308, -2156),
    (-3740, -2431, -3808), (-4340, 560, 3905)), 4, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0083 : BasePool := (.node gPool2p50_pool50Part0081
    gPool2p50_pool50Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0084 : BasePool := (.node gPool2p50_pool50Part0080
    gPool2p50_pool50Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0085 : BasePool := (.leaf ⟨((2585,
    -4940, -1820), (4940, 2977, -1064), (1820, -1064, 5473)), 4, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0086 : BasePool := (.leaf ⟨((-1055,
    -5464, -1852), (3560, 865, -4580), (4540, -1948, 3161)), 4, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0087 : BasePool := (.node gPool2p50_pool50Part0085
    gPool2p50_pool50Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0088 : BasePool := (.leaf ⟨((4265,
    808, -3944), (1880, 4681, 2992), (3560, -3440, 3145)), 4, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0089 : BasePool := (.leaf ⟨((-1827, -4986,
    -2490), (-810, -2355, 5310), (-5514, 1998, 45)), 0, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0090 : BasePool := (.node gPool2p50_pool50Part0088
    gPool2p50_pool50Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0091 : BasePool := (.node gPool2p50_pool50Part0087
    gPool2p50_pool50Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0092 : BasePool := (.node gPool2p50_pool50Part0084
    gPool2p50_pool50Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0093 : BasePool := (.node gPool2p50_pool50Part0077
    gPool2p50_pool50Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0094 : BasePool := (.leaf ⟨((-473, 5836, 340), (5164,
    577,
    -2720), (-2740, 80, -5185)), 1, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0095 : BasePool := (.leaf ⟨((1225, -3200, -4760), (2368,
    -4151, 3400), (-5224, -2632, 425)), 1, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0096 : BasePool := (.node gPool2p50_pool50Part0094
    gPool2p50_pool50Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0097 : BasePool := (.leaf ⟨((863, -3916, 4280), (-4084,
    2663, 3260), (-4120, -3460, -2335)), 1, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0098 : BasePool := (.leaf ⟨((-2975, 4900, -1240), (4828,
    2329, -2380), (-1496, -2228, -5215)), 2, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0099 : BasePool := (.node gPool2p50_pool50Part0097
    gPool2p50_pool50Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0100 : BasePool := (.node gPool2p50_pool50Part0096
    gPool2p50_pool50Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0101 : BasePool := (.leaf ⟨((-2975, -3400, -3740), (3592,
    1631, -4340), (3556, -4492, 1255)), 3, 1, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0102 : BasePool := (.leaf ⟨((-4033, -980, -4144), (140,
    -5735, 1220), (-4256, 740, 3967)), 3, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0103 : BasePool := (.node gPool2p50_pool50Part0101
    gPool2p50_pool50Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0104 : BasePool := (.leaf ⟨((3839, -548, -4400), (-4420,
    -935, -3740), (-352, 5764, -1025)), 4, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0105 : BasePool := (.leaf ⟨((-5065, -1160, -2720), (2936,
    -2615, -4352), (-352, -5120, 2839)), 4, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0106 : BasePool := (.node gPool2p50_pool50Part0104
    gPool2p50_pool50Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0107 : BasePool := (.node gPool2p50_pool50Part0103
    gPool2p50_pool50Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0108 : BasePool := (.node gPool2p50_pool50Part0100
    gPool2p50_pool50Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0109 : BasePool := (.leaf ⟨((4609, -2320, -2788), (1088,
    5185, -2516), (3460, 1460, 4505)),
    4, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0110 : BasePool := (.leaf ⟨((-4415, -2740, 2720), (3860,
    -3047, 3196), (-80, 4196, 4097)), 4, 6, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0111 : BasePool := (.node gPool2p50_pool50Part0109
    gPool2p50_pool50Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0112 : BasePool := (.leaf ⟨((4327, -3164, -2380), (3836,
    4223, 1360), (980, -2560, 5185)), 2, 1, 1,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0113 : BasePool := (.leaf ⟨((-665, -5420, -2140), (5068,
    -1601, 2480), (-2876, -1568, 4865)), 2, 1, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0114 : BasePool := (.node gPool2p50_pool50Part0112
    gPool2p50_pool50Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0115 : BasePool := (.node gPool2p50_pool50Part0111
    gPool2p50_pool50Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0116 : BasePool := (.leaf ⟨((2303, -2980, -4496), (-5180,
    -2585, -940), (-1504, 4340,
    -3647)), 2, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0117 : BasePool := (.leaf ⟨((3785, -4480, 40), (-2240,
    -1847, 5096), (-3880, -3304,
    -2903)), 2, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0118 : BasePool := (.node gPool2p50_pool50Part0116
    gPool2p50_pool50Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0119 : BasePool := (.leaf ⟨((4735, 2980, -1760), (-892,
    -1831, -5500), (-3344,
    4708, -1025)), 1, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0120 : BasePool := (.leaf ⟨((-3455, -3440, -3260), (4448,
    -961, -3700), (1636,
    -4652, 3175)), 1, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0121 : BasePool := (.node gPool2p50_pool50Part0119
    gPool2p50_pool50Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0122 : BasePool := (.node gPool2p50_pool50Part0118
    gPool2p50_pool50Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0123 : BasePool := (.node gPool2p50_pool50Part0115
    gPool2p50_pool50Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0124 : BasePool := (.node gPool2p50_pool50Part0108
    gPool2p50_pool50Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0125 : BasePool := (.node gPool2p50_pool50Part0093
    gPool2p50_pool50Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0126 : BasePool := (.node gPool2p50_pool50Part0062
    gPool2p50_pool50Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0127 : BasePool := (.leaf ⟨((1855,
    3040, 4660), (-5488, 191, 2060), (916, -5012, 2905)), 1, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0128 : BasePool := (.leaf ⟨((-1921, 5372,
    1360), (-2980, -2215, 4540), (4672, 796, 3455)), 2, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0129 : BasePool := (.node gPool2p50_pool50Part0127
    gPool2p50_pool50Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0130 : BasePool := (.leaf ⟨((1129, -928,
    5680), (-2720, 5015, 1360), (-5072, -2896, 535)), 3, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0131 : BasePool := (.leaf ⟨((-2201, 2732,
    -4700), (-3820, -4385, -760), (-3868, 2776, 3425)), 3, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0132 : BasePool := (.node gPool2p50_pool50Part0130
    gPool2p50_pool50Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0133 : BasePool := (.node gPool2p50_pool50Part0129
    gPool2p50_pool50Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0134 : BasePool := (.leaf ⟨((-1985, 2420, -4960), (5332,
    2201, -1060), (1424, -4868, -2945)), 4, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0135 : BasePool := (.leaf ⟨((-935, 1220, 5660), (4828,
    3329,
    80), (-3196, 4672, -1535)), 4, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0136 : BasePool := (.node gPool2p50_pool50Part0134
    gPool2p50_pool50Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0137 : BasePool := (.leaf ⟨((3383, -4256, 2200), (-544,
    -3017, -5000), (4760, 2680, -2135)), 4, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0138 : BasePool := (.leaf ⟨((3425, 760, -4700), (2936,
    -4895, 1348), (-3748, -3140, -3239)), 4, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0139 : BasePool := (.node gPool2p50_pool50Part0137
    gPool2p50_pool50Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0140 : BasePool := (.node gPool2p50_pool50Part0136
    gPool2p50_pool50Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0141 : BasePool := (.node gPool2p50_pool50Part0133
    gPool2p50_pool50Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0142 : BasePool := (.leaf ⟨((-833, 5780, -544), (5620,
    665,
    -1540), (-1456, -740, -5633)), 4, 2,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0143 : BasePool := (.leaf ⟨((-2665, -5120, -1040), (2432,
    -2249, 4840), (-4624, 1768, 3145)), 4, 1, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0144 : BasePool := (.node gPool2p50_pool50Part0142
    gPool2p50_pool50Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0145 : BasePool := (.leaf ⟨((1367, 2056, 5320), (-2744,
    5033, -1240), (-5000, -2200, 2135)), 4, 1, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0146 : BasePool := (.leaf ⟨((3645, -2586, 3798), (1290,
    -4077, -4014), (4410, 3330, -1965)), 0, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0147 : BasePool := (.node gPool2p50_pool50Part0145
    gPool2p50_pool50Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0148 : BasePool := (.node gPool2p50_pool50Part0144
    gPool2p50_pool50Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0149 : BasePool := (.leaf ⟨((-1825, -5240, -1900),
    (-4760,
    425, 3400), (-2900, 2600, -4385)), 3, 0,
    6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0150 : BasePool := (.leaf ⟨((-3161, -4580, 1852), (-1948,
    -865, -5464), (4540, -3560, -1055)), 1, 2, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0151 : BasePool := (.node gPool2p50_pool50Part0149
    gPool2p50_pool50Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0152 : BasePool := (.leaf ⟨((-2249, 1768, 5120), (-4840,
    -3145, -1040), (2432, -4624, 2665)), 2, 1,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0153 : BasePool := (.leaf ⟨((-217, 1580, 5644), (2380,
    5185,
    -1360), (-5356, 2240, -833)), 2, 2, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0154 : BasePool := (.node gPool2p50_pool50Part0152
    gPool2p50_pool50Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0155 : BasePool := (.node gPool2p50_pool50Part0151
    gPool2p50_pool50Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0156 : BasePool := (.node gPool2p50_pool50Part0148
    gPool2p50_pool50Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0157 : BasePool := (.node gPool2p50_pool50Part0141
    gPool2p50_pool50Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0158 : BasePool := (.leaf ⟨((-2593, -940, 5176), (-620,
    5785, 740), (-5224,
    -220, -2657)), 2, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0159 : BasePool := (.leaf ⟨((2303, -604, -5360), (-3004,
    4697, -1820), (4480, 3460,
    1535)), 2, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0160 : BasePool := (.node gPool2p50_pool50Part0158
    gPool2p50_pool50Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0161 : BasePool := (.leaf ⟨((-1985, -2420, -4960),
    (-5332,
    2201, 1060), (1424,
    4868, -2945)), 2, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0162 : BasePool := (.leaf ⟨((5593, 1276, 1220), (-476,
    4993,
    -3040), (-1700, 2800,
    4865)), 2, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0163 : BasePool := (.node gPool2p50_pool50Part0161
    gPool2p50_pool50Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0164 : BasePool := (.node gPool2p50_pool50Part0160
    gPool2p50_pool50Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0165 : BasePool := (.leaf ⟨((5695, -1088, 884), (-1360,
    -3391, 4588),
    (-340, -4660, -3545)), 2, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0166 : BasePool := (.leaf ⟨((-3455, -4708, 544), (4540,
    -3481, -1292),
    (1360, -340, 5695)), 3, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0167 : BasePool := (.node gPool2p50_pool50Part0165
    gPool2p50_pool50Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0168 : BasePool := (.leaf ⟨((4007, 2524, 3460), (3076,
    -4993, 80),
    (2980, 1760, -4735)), 4, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0169 : BasePool := (.leaf ⟨((1855, -3040, -4660), (5488,
    191, 2060), (-916,
    -5012, 2905)), 4, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0170 : BasePool := (.node gPool2p50_pool50Part0168
    gPool2p50_pool50Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0171 : BasePool := (.node gPool2p50_pool50Part0167
    gPool2p50_pool50Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0172 : BasePool := (.node gPool2p50_pool50Part0164
    gPool2p50_pool50Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0173 : BasePool := (.leaf ⟨((1375, 5000, -2740), (5528,
    -479, 1900), (1396, -3028, -4825)), 4, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0174 : BasePool := (.leaf ⟨((4735, -2980, 1760), (892,
    -1831,
    -5500), (3344, 4708, -1025)), 4, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0175 : BasePool := (.node gPool2p50_pool50Part0173
    gPool2p50_pool50Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0176 : BasePool := (.leaf ⟨((2359, -4312, 3200), (-3880,
    -3785, -2240), (3712, -1216, -4375)), 4, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0177 : BasePool := (.leaf ⟨((5705, -1064, -848), (-40,
    -3785, 4480), (-1360, -4352, -3689)), 4, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0178 : BasePool := (.node gPool2p50_pool50Part0176
    gPool2p50_pool50Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0179 : BasePool := (.node gPool2p50_pool50Part0175
    gPool2p50_pool50Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0180 : BasePool := (.leaf ⟨((1985, -4960,
    2420), (5120, 2615, 1160), (-2060, 1720, 5215)), 1, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0181 : BasePool := (.leaf ⟨((-4903, 2804, -1580),
    (-1396, -4447, -3560), (-2900, -2600, 4385)), 2, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0182 : BasePool := (.node gPool2p50_pool50Part0180
    gPool2p50_pool50Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0183 : BasePool := (.leaf ⟨((1985, 2860,
    -4720), (-4084, 4135, 788), (3712, 3020, 3391)), 3, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0184 : BasePool := (.leaf ⟨((3785, 40, 4480),
    (1064, -5705, -848), (4352, 1360, -3689)), 4, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0185 : BasePool := (.node gPool2p50_pool50Part0183
    gPool2p50_pool50Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0186 : BasePool := (.node gPool2p50_pool50Part0182
    gPool2p50_pool50Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0187 : BasePool := (.node gPool2p50_pool50Part0179
    gPool2p50_pool50Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0188 : BasePool := (.node gPool2p50_pool50Part0172
    gPool2p50_pool50Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0189 : BasePool := (.node gPool2p50_pool50Part0157
    gPool2p50_pool50Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0190 : BasePool := (.leaf ⟨((-3017, 544, -5000), (4256,
    3383, -2200), (2680, -4760, -2135)), 1, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0191 : BasePool := (.leaf ⟨((1375, -5000, 2740), (-5528,
    -479, 1900), (-1396, -3028, -4825)), 1, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0192 : BasePool := (.node gPool2p50_pool50Part0190
    gPool2p50_pool50Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0193 : BasePool := (.leaf ⟨((-4505, 2060, -3140), (1972,
    5471, 760), (3196, -472, -4895)), 3, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0194 : BasePool := (.leaf ⟨((3785, -1064, 4352), (-40,
    -5705, -1360), (4480, 848, -3689)), 3, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0195 : BasePool := (.node gPool2p50_pool50Part0193
    gPool2p50_pool50Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0196 : BasePool := (.node gPool2p50_pool50Part0192
    gPool2p50_pool50Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0197 : BasePool := (.leaf ⟨((-5593, 476, 1700), (-1700,
    -2975, -4760), (476, -5032, 2975)), 1, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0198 : BasePool := (.leaf ⟨((2335, -1220, 5240), (3260,
    4865, -320), (-4280, 3040, 2615)), 2, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0199 : BasePool := (.node gPool2p50_pool50Part0197
    gPool2p50_pool50Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0200 : BasePool := (.leaf ⟨((-1825, 5240, 1900), (4760,
    425,
    3400), (2900, 2600, -4385)), 2, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0201 : BasePool := (.leaf ⟨((1985, 4960, -2420), (-5120,
    2615, 1160), (2060, 1720, 5215)), 4, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0202 : BasePool := (.node gPool2p50_pool50Part0200
    gPool2p50_pool50Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0203 : BasePool := (.node gPool2p50_pool50Part0199
    gPool2p50_pool50Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0204 : BasePool := (.node gPool2p50_pool50Part0196
    gPool2p50_pool50Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0205 : BasePool := (.leaf ⟨((5185, -340, 2720), (-1580,
    4385, 3560), (-2240, -3880, 3785)), 4, 0,
    14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0206 : BasePool := (.leaf ⟨((1895, -340, 5540), (-3460,
    4505, 1460), (-4340, -3740, 1255)), 1, 0, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0207 : BasePool := (.node gPool2p50_pool50Part0205
    gPool2p50_pool50Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0208 : BasePool := (.leaf ⟨((1895, 340, -5540), (3460,
    4505,
    1460), (4340, -3740, 1255)), 4, 0, 2,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0209 : BasePool := (.leaf ⟨((1975, 2800, -4760), (2128,
    4279, 3400), (5096, -2872, 425)), 1, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0210 : BasePool := (.node gPool2p50_pool50Part0208
    gPool2p50_pool50Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0211 : BasePool := (.node gPool2p50_pool50Part0207
    gPool2p50_pool50Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0212 : BasePool := (.leaf ⟨((-4385, 3400, 1900), (3880,
    4063, 1684), (-340, 2516, -5287)), 1, 5, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0213 : BasePool := (.leaf ⟨((-4385, 2776, -2732), (760,
    -3425, -4700), (-3820, -3868, 2201)), 1, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0214 : BasePool := (.node gPool2p50_pool50Part0212
    gPool2p50_pool50Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0215 : BasePool := (.leaf ⟨((-5705, -656, 1192), (560,
    -5815, -520), (1240, -392, 5719)), 1, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0216 : BasePool := (.leaf ⟨((-1409, 388, -5680), (-5540,
    1255, 1460), (1312, 5716, 65)), 2, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0217 : BasePool := (.node gPool2p50_pool50Part0215
    gPool2p50_pool50Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0218 : BasePool := (.node gPool2p50_pool50Part0214
    gPool2p50_pool50Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0219 : BasePool := (.node gPool2p50_pool50Part0211
    gPool2p50_pool50Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0220 : BasePool := (.node gPool2p50_pool50Part0204
    gPool2p50_pool50Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0221 : BasePool := (.leaf ⟨((863, 4916, -3080), (-3316,
    -2137, -4340), (-4760, 2380,
    2465)), 2, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0222 : BasePool := (.leaf ⟨((-535, -5680, 1360), (-1360,
    -1207, -5576), (5680, -824,
    -1207)), 2, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0223 : BasePool := (.node gPool2p50_pool50Part0221
    gPool2p50_pool50Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0224 : BasePool := (.leaf ⟨((-935, -548, -5764), (-4420,
    3839, 352), (3740, 4400,
    -1025)), 2, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0225 : BasePool := (.leaf ⟨((-1025, 4400, -3740), (-5632,
    -1601, -340), (-1276, 3532,
    4505)), 3, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0226 : BasePool := (.node gPool2p50_pool50Part0224
    gPool2p50_pool50Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0227 : BasePool := (.node gPool2p50_pool50Part0223
    gPool2p50_pool50Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0228 : BasePool := (.leaf ⟨((-1409, -388, 5680), (5540,
    1255, 1460),
    (-1312, 5716, 65)), 3, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0229 : BasePool := (.leaf ⟨((-89, 5852, -380), (-380,
    -385,
    -5840), (-5852,
    -64, 385)), 3, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0230 : BasePool := (.node gPool2p50_pool50Part0228
    gPool2p50_pool50Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0231 : BasePool := (.leaf ⟨((1225, 5600, 1240), (5728,
    -1129, -560), (-296,
    1328, -5705)), 3, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0232 : BasePool := (.leaf ⟨((2329, -172, 5380), (340,
    5855,
    40), (-5372, 296,
    2335)), 3, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0233 : BasePool := (.node gPool2p50_pool50Part0231
    gPool2p50_pool50Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0234 : BasePool := (.node gPool2p50_pool50Part0230
    gPool2p50_pool50Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0235 : BasePool := (.node gPool2p50_pool50Part0227
    gPool2p50_pool50Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0236 : BasePool := (.leaf ⟨((-535, 5680, -1360), (1360,
    -1207,
    -5576), (-5680, -824, -1207)), 3, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0237 : BasePool := (.leaf ⟨((4135, -700, -4100), (-4100,
    287,
    -4184), (700, 5816, -287)), 3, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0238 : BasePool := (.node gPool2p50_pool50Part0236
    gPool2p50_pool50Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0239 : BasePool := (.leaf ⟨((-1255, -2156, -5308),
    (-4340,
    3905, -560), (3740, 3808, -2431)), 3, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0240 : BasePool := (.leaf ⟨((-1369, -1892, 5380), (5500,
    1025,
    1760), (-1508, 5456, 1535)), 4, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0241 : BasePool := (.node gPool2p50_pool50Part0239
    gPool2p50_pool50Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0242 : BasePool := (.node gPool2p50_pool50Part0238
    gPool2p50_pool50Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0243 : BasePool := (.leaf ⟨((1975, -2800, 4760),
    (-2128, 4279, 3400), (-5096, -2872, 425)), 4, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0244 : BasePool := (.leaf ⟨((-3425, 4700, -760), (-3868,
    -2201, 3820), (2776, 2732, 4385)), 4, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0245 : BasePool := (.node gPool2p50_pool50Part0243
    gPool2p50_pool50Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0246 : BasePool := (.leaf ⟨((4825, -1396, -3028),
    (-2740, 1375, -5000), (1900, 5528, 479)), 4, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0247 : BasePool := (.leaf ⟨((-5185, 1972, -1904), (1580,
    5479, 1372), (2240, 700, -5375)), 4, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0248 : BasePool := (.node gPool2p50_pool50Part0246
    gPool2p50_pool50Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0249 : BasePool := (.node gPool2p50_pool50Part0245
    gPool2p50_pool50Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0250 : BasePool := (.node gPool2p50_pool50Part0242
    gPool2p50_pool50Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0251 : BasePool := (.node gPool2p50_pool50Part0235
    gPool2p50_pool50Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0252 : BasePool := (.node gPool2p50_pool50Part0220
    gPool2p50_pool50Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0253 : BasePool := (.node gPool2p50_pool50Part0189
    gPool2p50_pool50Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0254 : BasePool := (.node gPool2p50_pool50Part0126
    gPool2p50_pool50Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0255 : BasePool := (.leaf ⟨((-65, -784, -5812), (-2240,
    5375, -700), (5420, 2212, -359)), 4, 5, 7,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0256 : BasePool := (.leaf ⟨((-1683, 306, 5610), (4050,
    4125,
    990), (-3894, 4158, -1395)), 0, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0257 : BasePool := (.node gPool2p50_pool50Part0255
    gPool2p50_pool50Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0258 : BasePool := (.leaf ⟨((-5715, -1194, 558), (-870,
    5283, 2394), (-990, 2250, -5325)), 0, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0259 : BasePool := (.leaf ⟨((-1865, 3400, -4400), (-5560,
    -1207, 1424), (-80, 4624, 3607)), 1, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0260 : BasePool := (.node gPool2p50_pool50Part0258
    gPool2p50_pool50Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0261 : BasePool := (.node gPool2p50_pool50Part0257
    gPool2p50_pool50Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0262 : BasePool := (.leaf ⟨((-1055, -4540, -3560),
    (-1852,
    -3161, 4580), (-5464, 1948, -865)), 3,
    1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0263 : BasePool := (.leaf ⟨((385, -4900, -3200), (5500,
    -793, 1876), (-2000, -3124, 4543)), 3, 5, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0264 : BasePool := (.node gPool2p50_pool50Part0262
    gPool2p50_pool50Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0265 : BasePool := (.leaf ⟨((-4865, 3260, -320), (-1700,
    -2023, 5236), (2800, 4436, 2623)), 3, 5,
    16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0266 : BasePool := (.leaf ⟨((-4735, -380, -3440), (2012,
    4441, -3260), (2816, -3812, -3455)), 4, 1, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0267 : BasePool := (.node gPool2p50_pool50Part0265
    gPool2p50_pool50Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0268 : BasePool := (.node gPool2p50_pool50Part0264
    gPool2p50_pool50Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0269 : BasePool := (.node gPool2p50_pool50Part0261
    gPool2p50_pool50Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0270 : BasePool := (.leaf ⟨((2465, 5236, 952), (140, 985,
    -5780), (-5320, 2452,
    289)), 4, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0271 : BasePool := (.leaf ⟨((191, 5488, 2060), (-3040,
    1855,
    -4660), (-5012, -916, 2905)),
    3, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0272 : BasePool := (.node gPool2p50_pool50Part0270
    gPool2p50_pool50Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0273 : BasePool := (.leaf ⟨((-5593, -476, -1700), (1700,
    -2975, -4760), (-476, -5032,
    2975)), 4, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0274 : BasePool := (.leaf ⟨((-2137, -3316, 4340), (4916,
    863, 3080), (-2380, 4760, 2465)),
    1, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0275 : BasePool := (.node gPool2p50_pool50Part0273
    gPool2p50_pool50Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0276 : BasePool := (.node gPool2p50_pool50Part0272
    gPool2p50_pool50Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0277 : BasePool := (.leaf ⟨((385, 4900, 3200), (-5500,
    -793,
    1876), (2000, -3124,
    4543)), 2, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0278 : BasePool := (.leaf ⟨((5635, 1610, 230), (1150,
    -4531,
    3542), (1150, -3358, -4669)),
    4, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0279 : BasePool := (.node gPool2p50_pool50Part0277
    gPool2p50_pool50Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0280 : BasePool := (.leaf ⟨((2465, -2380, 4760), (2380,
    -4199, -3332), (4760, 3332, -799)),
    1, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0281 : BasePool := (.leaf ⟨((2615, 5120, 1160), (-4960,
    1985, 2420), (1720, -2060, 5215)), 1, 0,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0282 : BasePool := (.node gPool2p50_pool50Part0280
    gPool2p50_pool50Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0283 : BasePool := (.node gPool2p50_pool50Part0279
    gPool2p50_pool50Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0284 : BasePool := (.node gPool2p50_pool50Part0276
    gPool2p50_pool50Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0285 : BasePool := (.node gPool2p50_pool50Part0269
    gPool2p50_pool50Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0286 : BasePool := (.leaf ⟨((-4125, 4050, 990), (306,
    1683,
    -5610),
    (-4158, -3894, -1395)), 0, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0287 : BasePool := (.leaf ⟨((-935, 340, -5780), (-4940,
    3007, 976), (3020,
    5024, -193)), 1, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0288 : BasePool := (.node gPool2p50_pool50Part0286
    gPool2p50_pool50Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0289 : BasePool := (.leaf ⟨((5185, -2636, 752), (340,
    2215,
    5420), (-2720,
    -4748, 2111)), 2, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0290 : BasePool := (.leaf ⟨((-5785, 220, -940), (-740,
    2657,
    5176), (620, 5224,
    -2593)), 3, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0291 : BasePool := (.node gPool2p50_pool50Part0289
    gPool2p50_pool50Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0292 : BasePool := (.node gPool2p50_pool50Part0288
    gPool2p50_pool50Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0293 : BasePool := (.leaf ⟨((2023, 4964, -2380), (964,
    2177,
    5360), (5420,
    -2240, -65)), 4, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0294 : BasePool := (.leaf ⟨((-4385, -2776, 2732), (-760,
    -3425, -4700), (3820,
    -3868, 2201)), 4, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0295 : BasePool := (.node gPool2p50_pool50Part0293
    gPool2p50_pool50Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0296 : BasePool := (.leaf ⟨((-3935, -280, 4340), (3640,
    -3415, 3080), (2380,
    4760, 2465)), 4, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0297 : BasePool := (.leaf ⟨((4865, 1700, -2800), (3260,
    -2023, 4436), (320, -5236,
    -2623)), 1, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0298 : BasePool := (.node gPool2p50_pool50Part0296
    gPool2p50_pool50Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0299 : BasePool := (.node gPool2p50_pool50Part0295
    gPool2p50_pool50Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0300 : BasePool := (.node gPool2p50_pool50Part0292
    gPool2p50_pool50Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0301 : BasePool := (.leaf ⟨((4505, 340, -3740), (-2516,
    -4063,
    -3400), (-2788, 4216, -2975)), 4, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0302 : BasePool := (.leaf ⟨((-1255, -4492, -3556), (4340,
    1631,
    -3592), (3740, -3400, 2975)), 1, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0303 : BasePool := (.node gPool2p50_pool50Part0301
    gPool2p50_pool50Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0304 : BasePool := (.leaf ⟨((-3937, 3484, 2600), (4316,
    2713,
    2900), (520, 3860, -4385)), 3, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0305 : BasePool := (.leaf ⟨((-4681, 2992, -1880), (3440,
    3145, -3560),
    (-808, -3944, -4265)), 4, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0306 : BasePool := (.node gPool2p50_pool50Part0304
    gPool2p50_pool50Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0307 : BasePool := (.node gPool2p50_pool50Part0303
    gPool2p50_pool50Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0308 : BasePool := (.leaf ⟨((5735, 1180, 340), (-1060,
    3937,
    4216), (620, -4184, 4063)), 4, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0309 : BasePool := (.leaf ⟨((-4865, 2480, -2140), (3200,
    4417, -2156),
    (700, -2956, -5017)), 4, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0310 : BasePool := (.node gPool2p50_pool50Part0308
    gPool2p50_pool50Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0311 : BasePool := (.leaf ⟨((-1955, -3266, 4462), (3910,
    -4163,
    -1334), (3910, 2530, 3565)), 1, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0312 : BasePool := (.leaf ⟨((289, -340, 5848), (-5780,
    935,
    340),
    (-952, -5780, -289)), 3, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0313 : BasePool := (.node gPool2p50_pool50Part0311
    gPool2p50_pool50Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0314 : BasePool := (.node gPool2p50_pool50Part0310
    gPool2p50_pool50Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0315 : BasePool := (.node gPool2p50_pool50Part0307
    gPool2p50_pool50Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0316 : BasePool := (.node gPool2p50_pool50Part0300
    gPool2p50_pool50Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0317 : BasePool := (.node gPool2p50_pool50Part0285
    gPool2p50_pool50Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0318 : BasePool := (.leaf ⟨((-5735,
    -140, -1220), (-1180, -985, 5660), (-340, 5780, 935)), 1, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0319 : BasePool := (.leaf ⟨((-65, 5680,
    1460), (-5360, 535, -2320), (-2380, -1360, 5185)), 2, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0320 : BasePool := (.node gPool2p50_pool50Part0318
    gPool2p50_pool50Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0321 : BasePool := (.leaf ⟨((-3145,
    -3560, 3440), (-4760, 1055, -3260), (1360, -4540, -3455)), 3, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0322 : BasePool := (.leaf ⟨((2397,
    5346, 270), (4590, -2205, 2910), (2754, -978, -5085)), 0, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0323 : BasePool := (.node gPool2p50_pool50Part0321
    gPool2p50_pool50Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0324 : BasePool := (.node gPool2p50_pool50Part0320
    gPool2p50_pool50Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0325 : BasePool := (.leaf ⟨((1683, -4050, -3894), (-306,
    -4125, 4158), (-5610, -990, -1395)), 0, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0326 : BasePool := (.leaf ⟨((2497, 5296, 340), (704,
    -703,
    5780), (5260, -2420, -935)), 1, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0327 : BasePool := (.node gPool2p50_pool50Part0325
    gPool2p50_pool50Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0328 : BasePool := (.leaf ⟨((-1847, 3304, 4480), (5096,
    2903, -40), (-2240, 3880, -3785)), 1, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0329 : BasePool := (.leaf ⟨((-3905, -4340, -560), (-3052,
    3239, -3820), (3136, -2252, -4415)), 1, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0330 : BasePool := (.node gPool2p50_pool50Part0328
    gPool2p50_pool50Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0331 : BasePool := (.node gPool2p50_pool50Part0327
    gPool2p50_pool50Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0332 : BasePool := (.node gPool2p50_pool50Part0324
    gPool2p50_pool50Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0333 : BasePool := (.leaf ⟨((-5633, 1540, 544), (-740,
    -665,
    -5780), (-1456, -5620, 833)), 1, 3, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0334 : BasePool := (.leaf ⟨((257, 5600, 1724), (-5840,
    385,
    -380), (-476, -1700, 5593)), 1, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0335 : BasePool := (.node gPool2p50_pool50Part0333
    gPool2p50_pool50Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0336 : BasePool := (.leaf ⟨((-535, 3440, -4720), (4624,
    3145, 1768), (3568, -3560, -2999)), 1, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0337 : BasePool := (.leaf ⟨((-415, -5560, 1820), (-5416,
    1055, 1988), (-2212, -1540, -5209)), 1, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0338 : BasePool := (.node gPool2p50_pool50Part0336
    gPool2p50_pool50Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0339 : BasePool := (.node gPool2p50_pool50Part0335
    gPool2p50_pool50Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0340 : BasePool := (.leaf ⟨((1367, -5320, -2056), (5000,
    2135, -2200), (2744, -1240, 5033)), 1, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0341 : BasePool := (.leaf ⟨((-3743, 4060, -1976), (2140,
    -665, -5420), (-3976, -4180, -1057)), 1, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0342 : BasePool := (.node gPool2p50_pool50Part0340
    gPool2p50_pool50Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0343 : BasePool := (.leaf ⟨((-2975, -3740, 3400), (3556,
    1255, 4492), (-3592, 4340, 1631)), 1, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0344 : BasePool := (.leaf ⟨((-3545, 3460, -3140), (-2524,
    -4735, -2368), (-3932, -80, 4351)), 1, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0345 : BasePool := (.node gPool2p50_pool50Part0343
    gPool2p50_pool50Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0346 : BasePool := (.node gPool2p50_pool50Part0342
    gPool2p50_pool50Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0347 : BasePool := (.node gPool2p50_pool50Part0339
    gPool2p50_pool50Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0348 : BasePool := (.node gPool2p50_pool50Part0332
    gPool2p50_pool50Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0349 : BasePool := (.leaf ⟨((-1921, -5380, 1328), (4828,
    -935, 3196), (-2720, 2140,
    4735)), 1, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0350 : BasePool := (.leaf ⟨((-1367, -3944, 4120), (4456,
    -3383, -1760), (3560, 2720,
    3785)), 1, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0351 : BasePool := (.node gPool2p50_pool50Part0349
    gPool2p50_pool50Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0352 : BasePool := (.leaf ⟨((-4375, 3200, 2240), (3712,
    2359, 3880), (1216, 4312,
    -3785)), 1, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0353 : BasePool := (.leaf ⟨((2303, -3004, -4480), (-604,
    4697, -3460), (5360, 1820,
    1535)), 1, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0354 : BasePool := (.node gPool2p50_pool50Part0352
    gPool2p50_pool50Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0355 : BasePool := (.node gPool2p50_pool50Part0351
    gPool2p50_pool50Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0356 : BasePool := (.leaf ⟨((935, -4420, 3740), (-1220,
    3553, 4504),
    (-5660, -1496, -353)), 1, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0357 : BasePool := (.leaf ⟨((-5065, 2936, -352), (-1160,
    -2615, -5120),
    (-2720, -4352, 2839)), 1, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0358 : BasePool := (.node gPool2p50_pool50Part0356
    gPool2p50_pool50Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0359 : BasePool := (.leaf ⟨((-3905, 3052, 3136), (-4340,
    -3239,
    -2252), (560, -3820, 4415)), 1, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0360 : BasePool := (.leaf ⟨((-1055, 5464, 1852), (-3560,
    865, -4580),
    (-4540, -1948, 3161)), 1, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0361 : BasePool := (.node gPool2p50_pool50Part0359
    gPool2p50_pool50Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0362 : BasePool := (.node gPool2p50_pool50Part0358
    gPool2p50_pool50Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0363 : BasePool := (.node gPool2p50_pool50Part0355
    gPool2p50_pool50Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0364 : BasePool := (.leaf ⟨((-1255, -5308, 2156),
    (3740, -2431, -3808), (4340, 560, 3905)), 1, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0365 : BasePool := (.leaf ⟨((4265, -808, 3944), (-1880,
    4681, 2992), (-3560, -3440, 3145)), 1, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0366 : BasePool := (.node gPool2p50_pool50Part0364
    gPool2p50_pool50Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0367 : BasePool := (.leaf ⟨((-599, 1768, -5560), (-5800,
    425, 760), (632, 5576, 1705)), 2, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0368 : BasePool := (.leaf ⟨((-1111, -4648, 3400), (-280,
    -3415,
    -4760), (5752, -1064, 425)), 2, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0369 : BasePool := (.node gPool2p50_pool50Part0367
    gPool2p50_pool50Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0370 : BasePool := (.node gPool2p50_pool50Part0366
    gPool2p50_pool50Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0371 : BasePool := (.leaf ⟨((2359, 3712, -3880), (3200,
    -4375, -2240), (-4312, -1216, -3785)), 2, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0372 : BasePool := (.leaf ⟨((-1111, -3400, 4648), (5752,
    -425, 1064), (-280, 4760, 3415)), 2, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0373 : BasePool := (.node gPool2p50_pool50Part0371
    gPool2p50_pool50Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0374 : BasePool := (.leaf ⟨((1375, 5260, -2200), (2356,
    -2585, -4708), (-5192, 220, -2719)), 2, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0375 : BasePool := (.leaf ⟨((-89, -380, 5852), (5852,
    -385,
    64), (380, 5840, 385)), 2, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0376 : BasePool := (.node gPool2p50_pool50Part0374
    gPool2p50_pool50Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0377 : BasePool := (.node gPool2p50_pool50Part0373
    gPool2p50_pool50Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0378 : BasePool := (.node gPool2p50_pool50Part0370
    gPool2p50_pool50Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0379 : BasePool := (.node gPool2p50_pool50Part0363
    gPool2p50_pool50Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0380 : BasePool := (.node gPool2p50_pool50Part0348
    gPool2p50_pool50Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0381 : BasePool := (.node gPool2p50_pool50Part0317
    gPool2p50_pool50Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0382 : BasePool := (.leaf ⟨((-5527, 1040, -1664), (1040,
    -2665, -5120), (-1664, -5120, 2327)), 2, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0383 : BasePool := (.leaf ⟨((1207, 5560, 1424), (-3400,
    1865, -4400), (-4624, 80, 3607)), 2, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0384 : BasePool := (.node gPool2p50_pool50Part0382
    gPool2p50_pool50Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0385 : BasePool := (.leaf ⟨((4841, -1888, -2720), (-2720,
    -5015, -1360), (-1888, 2384, -5015)), 2, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0386 : BasePool := (.leaf ⟨((2137, -4916, -2380), (3316,
    -863, 4760), (-4340, -3080, 2465)), 2, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0387 : BasePool := (.node gPool2p50_pool50Part0385
    gPool2p50_pool50Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0388 : BasePool := (.node gPool2p50_pool50Part0384
    gPool2p50_pool50Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0389 : BasePool := (.leaf ⟨((353, -4504, -3740), (1496,
    -3553, 4420), (-5660, -1220, 935)), 2, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0390 : BasePool := (.leaf ⟨((-1057, 1976, -5420), (-3976,
    3743, 2140), (4180, 4060, 665)), 2, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0391 : BasePool := (.node gPool2p50_pool50Part0389
    gPool2p50_pool50Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0392 : BasePool := (.leaf ⟨((3367, 4444, 1820), (-1444,
    -1183, 5560), (4580, -3640, 415)), 2, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0393 : BasePool := (.leaf ⟨((2615, 2936, -4352), (-1160,
    5065, 2720), (5120, -352, 2839)), 2, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0394 : BasePool := (.node gPool2p50_pool50Part0392
    gPool2p50_pool50Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0395 : BasePool := (.node gPool2p50_pool50Part0391
    gPool2p50_pool50Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0396 : BasePool := (.node gPool2p50_pool50Part0388
    gPool2p50_pool50Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0397 : BasePool := (.leaf ⟨((-5225, 544, -2608), (-1760,
    -5015, 2480), (-2000, 2992, 4631)), 2, 5,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0398 : BasePool := (.leaf ⟨((-4385, 3400, -1900), (760,
    3553, 4604), (3820, 3196, -3097)), 2, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0399 : BasePool := (.node gPool2p50_pool50Part0397
    gPool2p50_pool50Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0400 : BasePool := (.leaf ⟨((-935, 5644, 1292), (-4940,
    -95,
    -3160), (-3020, -1592, 4769)), 2, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0401 : BasePool := (.leaf ⟨((-1865, 5560, 80), (3400,
    1207,
    -4624), (-4400, -1424, -3607)), 2, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0402 : BasePool := (.node gPool2p50_pool50Part0400
    gPool2p50_pool50Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0403 : BasePool := (.node gPool2p50_pool50Part0399
    gPool2p50_pool50Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0404 : BasePool := (.leaf ⟨((5375, -784, 2212), (2240,
    65,
    -5420), (700, 5812, 359)), 2, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0405 : BasePool := (.leaf ⟨((-3815, 4180, -1540), (-2420,
    -3647, -3904), (-3740, -1904, 4097)), 2, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0406 : BasePool := (.node gPool2p50_pool50Part0404
    gPool2p50_pool50Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0407 : BasePool := (.leaf ⟨((-1225, -3200, 4760), (-4352,
    3689, 1360), (-3736, -3248, -3145)), 3, 1, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0408 : BasePool := (.leaf ⟨((-1207, 4624, -3400), (-1424,
    -3607, -4400), (-5560, -80, 1865)), 3, 1, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0409 : BasePool := (.node gPool2p50_pool50Part0407
    gPool2p50_pool50Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0410 : BasePool := (.node gPool2p50_pool50Part0406
    gPool2p50_pool50Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0411 : BasePool := (.node gPool2p50_pool50Part0403
    gPool2p50_pool50Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0412 : BasePool := (.node gPool2p50_pool50Part0396
    gPool2p50_pool50Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0413 : BasePool := (.leaf ⟨((-5119, 2608, -1180), (-2720,
    -5185, 340), (-892,
    844, 5735)), 3, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0414 : BasePool := (.leaf ⟨((1367, -2744, 5000), (-2056,
    -5033, -2200), (5320, -1240,
    -2135)), 3, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0415 : BasePool := (.node gPool2p50_pool50Part0413
    gPool2p50_pool50Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0416 : BasePool := (.leaf ⟨((-3295, -4760, -940), (3176,
    -2975, 3932), (-3668,
    1700, 4249)), 3, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0417 : BasePool := (.leaf ⟨((833, 1360, -5644), (3200,
    -4865, -700), (-4844, -2980,
    -1433)), 3, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0418 : BasePool := (.node gPool2p50_pool50Part0416
    gPool2p50_pool50Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0419 : BasePool := (.node gPool2p50_pool50Part0415
    gPool2p50_pool50Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0420 : BasePool := (.leaf ⟨((-2273, -5380, -536), (4540,
    -2215, 2980),
    (-2936, 740, 5023)), 3, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0421 : BasePool := (.leaf ⟨((-985, -4340, -3820), (1484,
    -3935, 4088), (-5588,
    -280, 1759)), 3, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0422 : BasePool := (.node gPool2p50_pool50Part0420
    gPool2p50_pool50Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0423 : BasePool := (.leaf ⟨((1559, 2800, -4912), (5488,
    -1975, 616), (-1360,
    -4760, -3145)), 3, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0424 : BasePool := (.leaf ⟨((-2537, -4720, -2384),
    (-3440,
    -535, 4720), (-4016,
    3440, -2537)), 3, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0425 : BasePool := (.node gPool2p50_pool50Part0423
    gPool2p50_pool50Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0426 : BasePool := (.node gPool2p50_pool50Part0422
    gPool2p50_pool50Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0427 : BasePool := (.node gPool2p50_pool50Part0419
    gPool2p50_pool50Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0428 : BasePool := (.leaf ⟨((-1631, -5620, -392), (908,
    -665, 5756), (-5560, 1540, 1055)), 3, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0429 : BasePool := (.leaf ⟨((5215, -1720, -2060), (2632,
    2399,
    4660), (-524, -5068, 2905)), 3, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0430 : BasePool := (.node gPool2p50_pool50Part0428
    gPool2p50_pool50Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0431 : BasePool := (.leaf ⟨((511, 5552, -1820), (2560,
    -1855,
    -4940), (-5252, -364, -2585)), 3, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0432 : BasePool := (.leaf ⟨((-65, 5360, 2380), (-2240,
    2177,
    -4964), (-5420, -964, 2023)), 3, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0433 : BasePool := (.node gPool2p50_pool50Part0431
    gPool2p50_pool50Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0434 : BasePool := (.node gPool2p50_pool50Part0430
    gPool2p50_pool50Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0435 : BasePool := (.leaf ⟨((-5015, 2720, 1360),
    (1760, 457, 5576), (2480, 5176, -1207)), 3, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0436 : BasePool := (.leaf ⟨((-65, -5812, 784), (5420,
    -359, -2212), (2240, 700, 5375)), 3, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0437 : BasePool := (.node gPool2p50_pool50Part0435
    gPool2p50_pool50Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0438 : BasePool := (.leaf ⟨((2465, -4760, -2380), (-5320,
    -2273, -964), (-140, 2564, -5273)), 3, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0439 : BasePool := (.leaf ⟨((-1255, 3556, -4492), (-3740,
    2975,
    3400), (4340, 3592, 1631)), 3, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0440 : BasePool := (.node gPool2p50_pool50Part0438
    gPool2p50_pool50Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0441 : BasePool := (.node gPool2p50_pool50Part0437
    gPool2p50_pool50Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0442 : BasePool := (.node gPool2p50_pool50Part0434
    gPool2p50_pool50Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0443 : BasePool := (.node gPool2p50_pool50Part0427
    gPool2p50_pool50Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0444 : BasePool := (.node gPool2p50_pool50Part0412
    gPool2p50_pool50Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0445 : BasePool := (.leaf ⟨((985, -5764, -452), (-4540,
    -1055, 3560), (-3580, -248, -4639)), 3, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0446 : BasePool := (.leaf ⟨((1225, -1888, 5416), (5600,
    1591, -712), (-1240, 5320, 2135)), 3, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0447 : BasePool := (.node gPool2p50_pool50Part0445
    gPool2p50_pool50Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0448 : BasePool := (.leaf ⟨((-3425, -3868, 2776), (-4700,
    2201, -2732), (760, -3820, -4385)), 3, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0449 : BasePool := (.leaf ⟨((415, -5560, -1820), (3640,
    -1183, 4444), (-4580, -1444, 3367)), 3, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0450 : BasePool := (.node gPool2p50_pool50Part0448
    gPool2p50_pool50Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0451 : BasePool := (.node gPool2p50_pool50Part0447
    gPool2p50_pool50Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0452 : BasePool := (.leaf ⟨((-4385, 3308, 2056), (1580,
    -1319, 5492), (3560, 4660, 95)), 3, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0453 : BasePool := (.leaf ⟨((-985, 3820, -4340), (5588,
    1759, 280), (1484, -4088, -3935)), 4, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0454 : BasePool := (.node gPool2p50_pool50Part0452
    gPool2p50_pool50Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0455 : BasePool := (.leaf ⟨((-3145, -4760, 1360), (-3736,
    1225, -4352), (3248, -3200, -3689)), 4, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0456 : BasePool := (.leaf ⟨((-5281, 2200, -1292), (-808,
    1375, 5644), (2420, 5260, -935)), 4, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0457 : BasePool := (.node gPool2p50_pool50Part0455
    gPool2p50_pool50Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0458 : BasePool := (.node gPool2p50_pool50Part0454
    gPool2p50_pool50Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0459 : BasePool := (.node gPool2p50_pool50Part0451
    gPool2p50_pool50Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0460 : BasePool := (.leaf ⟨((703, -3700, 4496), (1900,
    -4135, -3700), (5504, 1900, 703)), 4,
    3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0461 : BasePool := (.leaf ⟨((-2329, -3140, 4372), (-5372,
    1055, -2104), (340, -4840, -3295)), 4, 3,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0462 : BasePool := (.node gPool2p50_pool50Part0460
    gPool2p50_pool50Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0463 : BasePool := (.leaf ⟨((-935, -4420, 3740), (5092,
    -2431, -1600), (2756, 2992, 4225)), 4,
    4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0464 : BasePool := (.leaf ⟨((353, 5596, 1720), (796,
    -1753,
    5540), (5800, -100, -865)), 4, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0465 : BasePool := (.node gPool2p50_pool50Part0463
    gPool2p50_pool50Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0466 : BasePool := (.node gPool2p50_pool50Part0462
    gPool2p50_pool50Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0467 : BasePool := (.leaf ⟨((-2465, -2380, 4760), (-5068,
    -551, -2900), (1624, -5332, -1825)), 4,
    4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0468 : BasePool := (.leaf ⟨((1025, 5500, -1760), (-1892,
    -1369, -5380), (-5456, 1508, 1535)), 4, 4, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0469 : BasePool := (.node gPool2p50_pool50Part0467
    gPool2p50_pool50Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0470 : BasePool := (.leaf ⟨((-2335, 5380, 40), (-5372,
    -2329, -340), (-296, -172, 5855)), 4, 4, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0471 : BasePool := (.leaf ⟨((3169, -4792, -1180), (-1480,
    415, -5660), (4708, 3356, -985)), 4, 4, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0472 : BasePool := (.node gPool2p50_pool50Part0470
    gPool2p50_pool50Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0473 : BasePool := (.node gPool2p50_pool50Part0469
    gPool2p50_pool50Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0474 : BasePool := (.node gPool2p50_pool50Part0466
    gPool2p50_pool50Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0475 : BasePool := (.node gPool2p50_pool50Part0459
    gPool2p50_pool50Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0476 : BasePool := (.leaf ⟨((-535, -1712, 5584), (-80,
    5609,
    1712), (-5840,
    80, -535)), 4, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0477 : BasePool := (.leaf ⟨((-865, -4700, 3400), (4580,
    -2663, -2516), (3560, 2284,
    4063)), 4, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0478 : BasePool := (.node gPool2p50_pool50Part0476
    gPool2p50_pool50Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0479 : BasePool := (.leaf ⟨((415, 5660, -1480), (-5540,
    857,
    1724), (1880, 1276,
    5407)), 4, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0480 : BasePool := (.leaf ⟨((-2905, -5012, 916), (2060,
    -191, 5488), (-4660, 3040, 1855)),
    4, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0481 : BasePool := (.node gPool2p50_pool50Part0479
    gPool2p50_pool50Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0482 : BasePool := (.node gPool2p50_pool50Part0478
    gPool2p50_pool50Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0483 : BasePool := (.leaf ⟨((985, 5660, -1180), (3580,
    -1537, -4384), (-4540, 16,
    -3713)), 4, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0484 : BasePool := (.leaf ⟨((-3145, 4624, 1768), (3440,
    535,
    4720), (3560, 3568, -2999)),
    4, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0485 : BasePool := (.node gPool2p50_pool50Part0483
    gPool2p50_pool50Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0486 : BasePool := (.leaf ⟨((-5185, 2560, -980), (-1360,
    -4223, -3836), (-2380, -3164,
    4327)), 4, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0487 : BasePool := (.leaf ⟨((5635, -1610, -230), (-1150,
    -4531, 3542), (-1150, -3358,
    -4669)), 1, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0488 : BasePool := (.node gPool2p50_pool50Part0486
    gPool2p50_pool50Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0489 : BasePool := (.node gPool2p50_pool50Part0485
    gPool2p50_pool50Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0490 : BasePool := (.node gPool2p50_pool50Part0482
    gPool2p50_pool50Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0491 : BasePool := (.leaf ⟨((2465, 2380, -4760), (-2380,
    -4199,
    -3332), (-4760, 3332, -799)), 4, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0492 : BasePool := (.leaf ⟨((2615, -5120, -1160), (4960,
    1985, 2420),
    (-1720, -2060, 5215)), 4, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0493 : BasePool := (.node gPool2p50_pool50Part0491
    gPool2p50_pool50Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0494 : BasePool := (.leaf ⟨((-4735, -1760, 2980), (-2720,
    5015,
    -1360), (-2140, -2480, -4865)), 4, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0495 : BasePool := (.leaf ⟨((-4125, -4050, -990), (-306,
    1683,
    -5610), (4158, -3894, -1395)), 0, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0496 : BasePool := (.node gPool2p50_pool50Part0494
    gPool2p50_pool50Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0497 : BasePool := (.node gPool2p50_pool50Part0493
    gPool2p50_pool50Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0498 : BasePool := (.leaf ⟨((3645, 2586, -3798),
    (-1290, -4077, -4014), (-4410, 3330, -1965)), 0, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0499 : BasePool := (.leaf ⟨((-1827, 2490, 4986),
    (5514, 45, 1998), (810, 5310, -2355)), 0, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0500 : BasePool := (.node gPool2p50_pool50Part0498
    gPool2p50_pool50Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0501 : BasePool := (.leaf ⟨((-833, -5780, 544),
    (-5620, 665, -1540), (1456, -740, -5633)), 1, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0502 : BasePool := (.leaf ⟨((-2665, 5120, 1040), (-2432,
    -2249, 4840), (4624, 1768, 3145)), 1, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0503 : BasePool := (.node gPool2p50_pool50Part0501
    gPool2p50_pool50Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0504 : BasePool := (.node gPool2p50_pool50Part0500
    gPool2p50_pool50Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0505 : BasePool := (.node gPool2p50_pool50Part0497
    gPool2p50_pool50Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0506 : BasePool := (.node gPool2p50_pool50Part0490
    gPool2p50_pool50Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0507 : BasePool := (.node gPool2p50_pool50Part0475
    gPool2p50_pool50Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0508 : BasePool := (.node gPool2p50_pool50Part0444
    gPool2p50_pool50Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0509 : BasePool := (.node gPool2p50_pool50Part0381
    gPool2p50_pool50Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p50_pool50Part0510 : BasePool := (.node gPool2p50_pool50Part0254
    gPool2p50_pool50Part0509)

/-- Generated certificate root. -/
noncomputable def pool50 : BasePool := gPool2p50_pool50Part0510

theorem pool50_ok : poolValid 17 23 dirs17 dirs23 pool50 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
