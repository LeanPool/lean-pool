/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p43 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool43` for the quad geo pool2p43 case. -/
noncomputable abbrev gPool2p43_pool43Part0000 : BasePool := (.leaf ⟨((-5785, 220, 940), (-388,
    -5759, -1040), (884, -1088, 5695)), 4, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0001 : BasePool := (.leaf ⟨((415, 5660, -1480), (-3356,
    -985,
    -4708), (-4792, 1180, 3169)), 4, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0002 : BasePool := (.node gPool2p43_pool43Part0000
    gPool2p43_pool43Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0003 : BasePool := (.leaf ⟨((-857, 5540, 1724), (-5660,
    -415,
    -1480), (-1276, -1880, 5407)), 4, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0004 : BasePool := (.leaf ⟨((4543, -3124, 2000), (1876,
    -793,
    -5500), (3200, 4900, 385)), 4, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0005 : BasePool := (.node gPool2p43_pool43Part0003
    gPool2p43_pool43Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0006 : BasePool := (.node gPool2p43_pool43Part0002
    gPool2p43_pool43Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0007 : BasePool := (.leaf ⟨((4135, -3700, -1900),
    (3020, 4513, -2216), (2860, 584, 5087)), 4, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0008 : BasePool := (.leaf ⟨((4735, -892, 3344), (-2980,
    1831, 4708), (-1760, -5500, 1025)), 4, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0009 : BasePool := (.node gPool2p43_pool43Part0007
    gPool2p43_pool43Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0010 : BasePool := (.leaf ⟨((-5695, -1088, -884),
    (1040, -5759, 388), (-940, 220, 5785)), 4, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0011 : BasePool := (.leaf ⟨((-3105, 2760, -4140), (-4968,
    -1449, 2760), (276, 4968, 3105)), 0, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0012 : BasePool := (.node gPool2p43_pool43Part0010
    gPool2p43_pool43Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0013 : BasePool := (.node gPool2p43_pool43Part0009
    gPool2p43_pool43Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0014 : BasePool := (.node gPool2p43_pool43Part0006
    gPool2p43_pool43Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0015 : BasePool := (.leaf ⟨((5085, -2718,
    -1074), (-1710, -4515, 3330), (-2370, -2574, -4707)), 0, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0016 : BasePool := (.leaf ⟨((-5427, -210,
    2214), (-1614, -3645, -4302), (1530, -4590, 3315)), 0, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0017 : BasePool := (.node gPool2p43_pool43Part0015
    gPool2p43_pool43Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0018 : BasePool := (.leaf ⟨((-1965,
    3330, -4410), (-4770, 1341, 3138), (2790, 4638, 2259)), 0, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0019 : BasePool := (.leaf ⟨((865, -4580,
    3560), (1948, -3161, -4540), (5464, 1852, 1055)), 2, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0020 : BasePool := (.node gPool2p43_pool43Part0018
    gPool2p43_pool43Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0021 : BasePool := (.node gPool2p43_pool43Part0017
    gPool2p43_pool43Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0022 : BasePool := (.leaf ⟨((-5185, 1904, 1972), (-2240,
    -5375, -700), (1580, -1372, 5479)), 2, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0023 : BasePool := (.leaf ⟨((-5215, 1160, -2420), (2680,
    2527, -4564), (140, -5164, -2777)), 2, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0024 : BasePool := (.node gPool2p43_pool43Part0022
    gPool2p43_pool43Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0025 : BasePool := (.leaf ⟨((-833, 5780, 544), (-4340,
    -985,
    3820), (3856, 140, 4417)), 3, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0026 : BasePool := (.leaf ⟨((-1183, 4444, -3640), (1444,
    -3367, -4580), (-5560, -1820, -415)), 3, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0027 : BasePool := (.node gPool2p43_pool43Part0025
    gPool2p43_pool43Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0028 : BasePool := (.node gPool2p43_pool43Part0024
    gPool2p43_pool43Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0029 : BasePool := (.node gPool2p43_pool43Part0021
    gPool2p43_pool43Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0030 : BasePool := (.node gPool2p43_pool43Part0014
    gPool2p43_pool43Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0031 : BasePool := (.leaf ⟨((95, -1592, 5644), (-3160,
    -4769, -1292), (4940, -3020, -935)),
    4, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0032 : BasePool := (.leaf ⟨((-4077, 4014, 1290), (3330,
    1965, 4410), (2586, 3798, -3645)), 0, 1, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0033 : BasePool := (.node gPool2p43_pool43Part0031
    gPool2p43_pool43Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0034 : BasePool := (.leaf ⟨((-1601, 5632, -340), (-4400,
    -1025, 3740), (3532, 1276, 4505)), 2, 1, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0035 : BasePool := (.leaf ⟨((385, 3200, 4900), (-5600,
    -1225, 1240), (1700, -4760, 2975)), 3, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0036 : BasePool := (.node gPool2p43_pool43Part0034
    gPool2p43_pool43Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0037 : BasePool := (.node gPool2p43_pool43Part0033
    gPool2p43_pool43Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0038 : BasePool := (.leaf ⟨((1255, 1460, -5540), (-1228,
    -5471, -1720), (-5596, 1528, -865)), 3, 4,
    6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0039 : BasePool := (.leaf ⟨((-1375, -5000, -2740),
    (-2200,
    -2135, 5000), (-5260, 2200, -1375)), 3, 0, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0040 : BasePool := (.node gPool2p43_pool43Part0038
    gPool2p43_pool43Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0041 : BasePool := (.leaf ⟨((1395, -5082, 2574), (-5610,
    -765, 1530), (-990, -2826, -5043)), 0, 5,
    12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0042 : BasePool := (.leaf ⟨((-2585, -5180, -940), (-3332,
    799, 4760), (-4076, 2632, -3295)), 2, 1, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0043 : BasePool := (.node gPool2p43_pool43Part0041
    gPool2p43_pool43Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0044 : BasePool := (.node gPool2p43_pool43Part0040
    gPool2p43_pool43Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0045 : BasePool := (.node gPool2p43_pool43Part0037
    gPool2p43_pool43Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0046 : BasePool := (.leaf ⟨((-65, 5680, 1460), (-1312,
    1409,
    -5540), (-5716, -388,
    1255)), 2, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0047 : BasePool := (.leaf ⟨((3241, 4888, -40), (4760,
    -3145,
    1360), (1112, -784, -5705)),
    2, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0048 : BasePool := (.node gPool2p43_pool43Part0046
    gPool2p43_pool43Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0049 : BasePool := (.leaf ⟨((985, -140, 5780), (3820,
    4417,
    -544), (-4340, 3856, 833)), 2,
    5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0050 : BasePool := (.leaf ⟨((2215, 5380, 740), (4540,
    -2273,
    2936), (2980, -536, -5023)), 2, 5, 7,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0051 : BasePool := (.node gPool2p43_pool43Part0049
    gPool2p43_pool43Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0052 : BasePool := (.node gPool2p43_pool43Part0048
    gPool2p43_pool43Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0053 : BasePool := (.leaf ⟨((1705, 2728, 4904), (4840,
    1879,
    -2728), (-2840, 4840, -1705)),
    2, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0054 : BasePool := (.leaf ⟨((-4163, 3266, -2530), (-3910,
    -1955, 3910), (1334, 4462, 3565)), 4, 1,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0055 : BasePool := (.node gPool2p43_pool43Part0053
    gPool2p43_pool43Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0056 : BasePool := (.leaf ⟨((-5185, -1972, -1904), (-340,
    4505, -3740), (2720, -3196, -4097)), 2,
    6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0057 : BasePool := (.leaf ⟨((-4199, -3332, 2380), (-3332,
    799, -4760), (2380, -4760, -2465)), 1, 1, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0058 : BasePool := (.node gPool2p43_pool43Part0056
    gPool2p43_pool43Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0059 : BasePool := (.node gPool2p43_pool43Part0055
    gPool2p43_pool43Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0060 : BasePool := (.node gPool2p43_pool43Part0052
    gPool2p43_pool43Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0061 : BasePool := (.node gPool2p43_pool43Part0045
    gPool2p43_pool43Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0062 : BasePool := (.node gPool2p43_pool43Part0030
    gPool2p43_pool43Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0063 : BasePool := (.leaf ⟨((-3455, 1360, 4540), (3440,
    -3145,
    3560), (3260, 4760, 1055)), 1, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0064 : BasePool := (.leaf ⟨((-95, -3160, 4940), (-3560,
    -3895, -2560),
    (4660, -3040, -1855)), 4, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0065 : BasePool := (.node gPool2p43_pool43Part0063
    gPool2p43_pool43Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0066 : BasePool := (.leaf ⟨((4515, -3366, 1638), (-630,
    -3213,
    -4866), (3690, 3570, -2835)), 0, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0067 : BasePool := (.leaf ⟨((1055, 3260, -4760), (4540,
    -3455,
    -1360), (-3560, -3440, -3145)), 2, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0068 : BasePool := (.node gPool2p43_pool43Part0066
    gPool2p43_pool43Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0069 : BasePool := (.node gPool2p43_pool43Part0065
    gPool2p43_pool43Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0070 : BasePool := (.leaf ⟨((4505, 2060, -3140),
    (-3740, 2905, -3460), (340, 4660, 3545)), 2, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0071 : BasePool := (.leaf ⟨((-4275, -450, -3990),
    (-1026, 5757, 450), (3882, 1026, -4275)), 0, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0072 : BasePool := (.node gPool2p43_pool43Part0070
    gPool2p43_pool43Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0073 : BasePool := (.leaf ⟨((1683, 4050, -3894),
    (306, -4125, -4158), (-5610, 990, -1395)), 0, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0074 : BasePool := (.leaf ⟨((2205, -1926, -5082),
    (3690, 4557, -126), (3990, -3150, 2925)), 0, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0075 : BasePool := (.node gPool2p43_pool43Part0073
    gPool2p43_pool43Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0076 : BasePool := (.node gPool2p43_pool43Part0072
    gPool2p43_pool43Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0077 : BasePool := (.node gPool2p43_pool43Part0069
    gPool2p43_pool43Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0078 : BasePool := (.leaf ⟨((-3295, -940, 4760), (340,
    5695,
    1360), (-4840, 1040, -3145)), 1, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0079 : BasePool := (.leaf ⟨((-3895, -3040, 3160), (-2560,
    -1855, -4940), (3560, -4660, -95)), 2, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0080 : BasePool := (.node gPool2p43_pool43Part0078
    gPool2p43_pool43Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0081 : BasePool := (.leaf ⟨((425, 2600, -5240), (3400,
    -4385, -1900), (-4760, -2900, -1825)), 2, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0082 : BasePool := (.leaf ⟨((5735, 1180, -340), (-140,
    -985,
    -5780), (-1220, 5660, -935)), 3, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0083 : BasePool := (.node gPool2p43_pool43Part0081
    gPool2p43_pool43Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0084 : BasePool := (.node gPool2p43_pool43Part0080
    gPool2p43_pool43Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0085 : BasePool := (.leaf ⟨((-1005, -4590, 3510), (-1566,
    -3213, -4650), (5562, -1734, -675)), 0, 1, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0086 : BasePool := (.leaf ⟨((-2925, -3150, 3990), (4914,
    -573, 3150), (-1302, 4914, 2925)), 0, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0087 : BasePool := (.node gPool2p43_pool43Part0085
    gPool2p43_pool43Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0088 : BasePool := (.leaf ⟨((4029, 1530, -3978), (-2790,
    5085, -870), (3222, 2490, 4221)), 0, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0089 : BasePool := (.leaf ⟨((819, -870, -5742), (870,
    -5715,
    990), (-5742, -990, -669)), 0, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0090 : BasePool := (.node gPool2p43_pool43Part0088
    gPool2p43_pool43Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0091 : BasePool := (.node gPool2p43_pool43Part0087
    gPool2p43_pool43Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0092 : BasePool := (.node gPool2p43_pool43Part0084
    gPool2p43_pool43Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0093 : BasePool := (.node gPool2p43_pool43Part0077
    gPool2p43_pool43Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0094 : BasePool := (.leaf ⟨((-2835, -5130, -210), (-3690,
    1869, 4158), (-3570, 2142,
    -4131)), 0, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0095 : BasePool := (.leaf ⟨((3315, 1530, -4590), (3510,
    3069, 3558), (3330, -4758, 819)),
    0, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0096 : BasePool := (.node gPool2p43_pool43Part0094
    gPool2p43_pool43Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0097 : BasePool := (.leaf ⟨((679, 5572, -1700), (3260,
    1055,
    4760), (4828, -1496, -2975)),
    1, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0098 : BasePool := (.leaf ⟨((4681, 808, -3440), (-1880,
    -4265, -3560), (-2992, 3944, -3145)), 1, 1,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0099 : BasePool := (.node gPool2p43_pool43Part0097
    gPool2p43_pool43Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0100 : BasePool := (.node gPool2p43_pool43Part0096
    gPool2p43_pool43Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0101 : BasePool := (.leaf ⟨((425, -3400, 4760), (-5752,
    -1111, -280), (1064, -4648,
    -3415)), 1, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0102 : BasePool := (.leaf ⟨((-5287, 884, -2380), (1484,
    5537, -1240), (2060, -1720,
    -5215)), 1, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0103 : BasePool := (.node gPool2p43_pool43Part0101
    gPool2p43_pool43Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0104 : BasePool := (.leaf ⟨((2471, 4940, -1972), (-5228,
    1855, -1904), (-980,
    2560, 5185)), 1, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0105 : BasePool := (.leaf ⟨((4777, 3400, 136), (1720,
    -2615,
    4960), (2936, -4000,
    -3127)), 1, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0106 : BasePool := (.node gPool2p43_pool43Part0104
    gPool2p43_pool43Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0107 : BasePool := (.node gPool2p43_pool43Part0103
    gPool2p43_pool43Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0108 : BasePool := (.node gPool2p43_pool43Part0100
    gPool2p43_pool43Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0109 : BasePool := (.leaf ⟨((5033, -1240, 2744), (2200,
    -2135,
    -5000), (2056, 5320, -1367)), 1, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0110 : BasePool := (.leaf ⟨((4279, 2800, 2872), (2128,
    1975,
    -5096),
    (-3400, 4760, 425)), 1, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0111 : BasePool := (.node gPool2p43_pool43Part0109
    gPool2p43_pool43Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0112 : BasePool := (.leaf ⟨((-4711, 1700, -3052), (1948,
    -2975,
    -4664), (-2900, -4760, 1825)), 1, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0113 : BasePool := (.leaf ⟨((4385, -340, -3880), (3796,
    -935, 4372),
    (-872, -5780, -479)), 1, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0114 : BasePool := (.node gPool2p43_pool43Part0112
    gPool2p43_pool43Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0115 : BasePool := (.node gPool2p43_pool43Part0111
    gPool2p43_pool43Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0116 : BasePool := (.leaf ⟨((4769, 2420, 2408), (308,
    3815,
    -4444), (-3400, 3740, 2975)), 1, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0117 : BasePool := (.leaf ⟨((-2329, -340, 5372), (-172,
    5855, 296),
    (-5380, -40, -2335)), 1, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0118 : BasePool := (.node gPool2p43_pool43Part0116
    gPool2p43_pool43Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0119 : BasePool := (.leaf ⟨((-4415, -3860, -80), (1844,
    -2215, 5108),
    (-3392, 3820, 2881)), 1, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0120 : BasePool := (.leaf ⟨((1225, 1240, -5600), (-5416,
    2135, -712), (1888,
    5320, 1591)), 1, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0121 : BasePool := (.node gPool2p43_pool43Part0119
    gPool2p43_pool43Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0122 : BasePool := (.node gPool2p43_pool43Part0118
    gPool2p43_pool43Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0123 : BasePool := (.node gPool2p43_pool43Part0115
    gPool2p43_pool43Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0124 : BasePool := (.node gPool2p43_pool43Part0108
    gPool2p43_pool43Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0125 : BasePool := (.node gPool2p43_pool43Part0093
    gPool2p43_pool43Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0126 : BasePool := (.node gPool2p43_pool43Part0062
    gPool2p43_pool43Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0127 : BasePool := (.leaf ⟨((-1705,
    -5560, -760), (5176, -1865, 2032), (-2168, -80, 5449)), 1, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0128 : BasePool := (.leaf ⟨((5593, -1220,
    1276), (1700, 4865, -2800), (-476, 3040, 4993)), 1, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0129 : BasePool := (.node gPool2p43_pool43Part0127
    gPool2p43_pool43Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0130 : BasePool := (.leaf ⟨((-2401,
    -5032, 1820), (3400, -2975, -3740), (4132, -476, 4135)), 1, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0131 : BasePool := (.leaf ⟨((-3937, -3484,
    2600), (-4316, 2713, -2900), (520, -3860, -4385)), 1, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0132 : BasePool := (.node gPool2p43_pool43Part0130
    gPool2p43_pool43Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0133 : BasePool := (.node gPool2p43_pool43Part0129
    gPool2p43_pool43Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0134 : BasePool := (.leaf ⟨((-1057, 1976, 5420), (-3976,
    3743, -2140), (-4180, -4060, 665)), 1, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0135 : BasePool := (.leaf ⟨((-4225, -4000, 740), (-2032,
    1151, -5380), (3524, -4132, -2215)), 1, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0136 : BasePool := (.node gPool2p43_pool43Part0134
    gPool2p43_pool43Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0137 : BasePool := (.leaf ⟨((-5351, 1468, 1900), (-1220,
    2335, -5240), (-2068, -5176, -1825)), 1, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0138 : BasePool := (.leaf ⟨((-4511, 3748, 40), (-3740,
    -4505, 340), (248, 236, 5855)), 1, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0139 : BasePool := (.node gPool2p43_pool43Part0137
    gPool2p43_pool43Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0140 : BasePool := (.node gPool2p43_pool43Part0136
    gPool2p43_pool43Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0141 : BasePool := (.node gPool2p43_pool43Part0133
    gPool2p43_pool43Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0142 : BasePool := (.leaf ⟨((-4865, 2980, 1360), (-700,
    1433, -5644), (-3200, -4844, -833)), 1, 6,
    4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0143 : BasePool := (.leaf ⟨((5215, -524, 2632), (-2060,
    2905, 4660), (-1720, -5068, 2399)), 1, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0144 : BasePool := (.node gPool2p43_pool43Part0142
    gPool2p43_pool43Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0145 : BasePool := (.leaf ⟨((2465, 4760, -2380), (5320,
    -2273, 964), (-140, -2564, -5273)), 1, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0146 : BasePool := (.leaf ⟨((-1705, -5176, 2168), (5560,
    -1865, -80), (760, 2032, 5449)), 1, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0147 : BasePool := (.node gPool2p43_pool43Part0145
    gPool2p43_pool43Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0148 : BasePool := (.node gPool2p43_pool43Part0144
    gPool2p43_pool43Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0149 : BasePool := (.leaf ⟨((-4865, -3260, -320), (1700,
    -2023, -5236), (2800, -4436, 2623)), 1, 6, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0150 : BasePool := (.leaf ⟨((-2465, -140, 5320), (-2380,
    5273, -964), (-4760, -2564, -2273)), 1, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0151 : BasePool := (.node gPool2p43_pool43Part0149
    gPool2p43_pool43Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0152 : BasePool := (.leaf ⟨((935, 2420, -5260), (-5780,
    703,
    -704), (340, 5296, 2497)), 1, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0153 : BasePool := (.leaf ⟨((-5089, 2648, -1220), (-2680,
    -5215, -140), (-1148, 436, 5735)), 2, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0154 : BasePool := (.node gPool2p43_pool43Part0152
    gPool2p43_pool43Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0155 : BasePool := (.node gPool2p43_pool43Part0151
    gPool2p43_pool43Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0156 : BasePool := (.node gPool2p43_pool43Part0148
    gPool2p43_pool43Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0157 : BasePool := (.node gPool2p43_pool43Part0141
    gPool2p43_pool43Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0158 : BasePool := (.leaf ⟨((-5695, -340, 1360), (-1396,
    1895, -5372), (-128, -5540,
    -1921)), 2, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0159 : BasePool := (.leaf ⟨((-3391, -1360, 4588), (-1088,
    5695, 884), (-4660, -340,
    -3545)), 2, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0160 : BasePool := (.node gPool2p43_pool43Part0158
    gPool2p43_pool43Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0161 : BasePool := (.leaf ⟨((-4993, 1760, 2524), (-80,
    4735,
    -3460), (-3076, -2980,
    -4007)), 2, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0162 : BasePool := (.leaf ⟨((-4505, 340, 3740), (-236,
    -5855, 248), (3748, 40, 4511)), 2,
    3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0163 : BasePool := (.node gPool2p43_pool43Part0161
    gPool2p43_pool43Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0164 : BasePool := (.node gPool2p43_pool43Part0160
    gPool2p43_pool43Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0165 : BasePool := (.leaf ⟨((-5287, -2380, -884), (2380,
    -3935, -3640), (884, -3640,
    4513)), 2, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0166 : BasePool := (.leaf ⟨((833, 3200, -4844), (-1360,
    4865, 2980), (5644, 700, 1433)),
    2, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0167 : BasePool := (.node gPool2p43_pool43Part0165
    gPool2p43_pool43Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0168 : BasePool := (.leaf ⟨((2905, -3740, -3460), (2492,
    -2431, 4720), (-4444, -3808,
    385)), 2, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0169 : BasePool := (.leaf ⟨((-3905, 3808, 2156), (560,
    -2431, 5308), (4340, 3740, 1255)), 2,
    6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0170 : BasePool := (.node gPool2p43_pool43Part0168
    gPool2p43_pool43Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0171 : BasePool := (.node gPool2p43_pool43Part0167
    gPool2p43_pool43Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0172 : BasePool := (.node gPool2p43_pool43Part0164
    gPool2p43_pool43Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0173 : BasePool := (.leaf ⟨((4415, -2380, 3040), (3820,
    2023, -3964), (560,
    4964, 3073)), 2, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0174 : BasePool := (.leaf ⟨((535, 3568, -4624), (-4720,
    2999, 1768), (3440, 3560,
    3145)), 2, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0175 : BasePool := (.node gPool2p43_pool43Part0173
    gPool2p43_pool43Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0176 : BasePool := (.leaf ⟨((2945, 4604, 2128), (-4060,
    665,
    4180), (3040, -3572,
    3521)), 2, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0177 : BasePool := (.leaf ⟨((-2135, -4184, 3512), (4760,
    425, 3400), (-2680, 4088, 3241)),
    2, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0178 : BasePool := (.node gPool2p43_pool43Part0176
    gPool2p43_pool43Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0179 : BasePool := (.node gPool2p43_pool43Part0175
    gPool2p43_pool43Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0180 : BasePool := (.leaf ⟨((-3935, -2380, 3640), (2828,
    2329, 4580), (-3304,
    4828, -415)), 3, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0181 : BasePool := (.leaf ⟨((-5665, 1480, -340), (-88,
    991,
    5780), (1516, 5588,
    -935)), 3, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0182 : BasePool := (.node gPool2p43_pool43Part0180
    gPool2p43_pool43Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0183 : BasePool := (.leaf ⟨((-3145, -4760, -1360),
    (-4888,
    3241, -40), (784, 1112,
    -5705)), 3, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0184 : BasePool := (.leaf ⟨((3127, 2936, 4000), (-136,
    4777,
    -3400), (-4960, 1720, 2615)),
    3, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0185 : BasePool := (.node gPool2p43_pool43Part0183
    gPool2p43_pool43Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0186 : BasePool := (.node gPool2p43_pool43Part0182
    gPool2p43_pool43Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0187 : BasePool := (.node gPool2p43_pool43Part0179
    gPool2p43_pool43Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0188 : BasePool := (.node gPool2p43_pool43Part0172
    gPool2p43_pool43Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0189 : BasePool := (.node gPool2p43_pool43Part0157
    gPool2p43_pool43Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0190 : BasePool := (.leaf ⟨((4063, -4216, 340), (4184,
    3937, -1180), (620, 1060, 5735)), 3, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0191 : BasePool := (.leaf ⟨((73, 5864, -80), (-536, -73,
    -5840),
    (-5840, 80, 535)), 3, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0192 : BasePool := (.node gPool2p43_pool43Part0190
    gPool2p43_pool43Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0193 : BasePool := (.leaf ⟨((5375, 700, 2240), (-1372,
    5479,
    1580),
    (-1904, -1972, 5185)), 3, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0194 : BasePool := (.leaf ⟨((3967, 4256, -740), (4144,
    -4033, -980), (-1220,
    140, -5735)), 3, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0195 : BasePool := (.node gPool2p43_pool43Part0193
    gPool2p43_pool43Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0196 : BasePool := (.node gPool2p43_pool43Part0192
    gPool2p43_pool43Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0197 : BasePool := (.leaf ⟨((-2881, -5108, 80), (-3820,
    2215, 3860),
    (-3392, 1844, -4415)), 3, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0198 : BasePool := (.leaf ⟨((-3455, -4540, 1360), (-796,
    2215, 5372),
    (-4672, 2980, -1921)), 3, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0199 : BasePool := (.node gPool2p43_pool43Part0197
    gPool2p43_pool43Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0200 : BasePool := (.leaf ⟨((4639, -3460, 952), (-1148,
    -2905,
    -4964), (3400, 3740, -2975)), 3, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0201 : BasePool := (.leaf ⟨((4225, 3740, 1600), (2756,
    -935,
    -5092),
    (-2992, 4420, -2431)), 3, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0202 : BasePool := (.node gPool2p43_pool43Part0200
    gPool2p43_pool43Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0203 : BasePool := (.node gPool2p43_pool43Part0199
    gPool2p43_pool43Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0204 : BasePool := (.node gPool2p43_pool43Part0196
    gPool2p43_pool43Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0205 : BasePool := (.leaf ⟨((5471, -2060, -472),
    (1972, 4505, 3196), (-760, -3140, 4895)), 3, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0206 : BasePool := (.leaf ⟨((-5185, 340, 2720), (-844,
    -5735, -892), (2608, -1180, 5119)), 3, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0207 : BasePool := (.node gPool2p43_pool43Part0205
    gPool2p43_pool43Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0208 : BasePool := (.leaf ⟨((-1151, -4000, 4132),
    (2032, -4225, -3524), (5380, 740, 2215)), 3, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0209 : BasePool := (.leaf ⟨((5855, 340, -40), (-236,
    4505, 3748), (248, -3740, 4511)), 3, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0210 : BasePool := (.node gPool2p43_pool43Part0208
    gPool2p43_pool43Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0211 : BasePool := (.node gPool2p43_pool43Part0207
    gPool2p43_pool43Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0212 : BasePool := (.leaf ⟨((3967, 1220, 4144),
    (-740, 5735, -980), (-4256, 140, 4033)), 3, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0213 : BasePool := (.leaf ⟨((-2431, -5120, 1508), (2992,
    65, 5044), (-4420, 2860, 2585)), 3, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0214 : BasePool := (.node gPool2p43_pool43Part0212
    gPool2p43_pool43Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0215 : BasePool := (.leaf ⟨((3895, 4352, -536), (-2560,
    2839, 4448), (3560, -2720, 3785)), 3, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0216 : BasePool := (.leaf ⟨((-2135, -712, 5416), (-5320,
    1591,
    -1888), (-1240, -5600, -1225)), 3, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0217 : BasePool := (.node gPool2p43_pool43Part0215
    gPool2p43_pool43Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0218 : BasePool := (.node gPool2p43_pool43Part0214
    gPool2p43_pool43Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0219 : BasePool := (.node gPool2p43_pool43Part0211
    gPool2p43_pool43Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0220 : BasePool := (.node gPool2p43_pool43Part0204
    gPool2p43_pool43Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0221 : BasePool := (.leaf ⟨((-5503,
    -1904, 700), (896, -4097, -4100), (1820, -3740, 4135)), 4, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0222 : BasePool := (.leaf ⟨((-3145, -4760,
    1360), (-4888, 3241, 40), (-784, -1112, -5705)), 4, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0223 : BasePool := (.node gPool2p43_pool43Part0221
    gPool2p43_pool43Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0224 : BasePool := (.leaf ⟨((-3937, -4316,
    520), (3484, -2713, 3860), (-2600, 2900, 4385)), 4, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0225 : BasePool := (.leaf ⟨((95, -4940, 3160),
    (-52, -3161, -4940), (5864, 52, -95)), 4, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0226 : BasePool := (.node gPool2p43_pool43Part0224
    gPool2p43_pool43Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0227 : BasePool := (.node gPool2p43_pool43Part0223
    gPool2p43_pool43Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0228 : BasePool := (.leaf ⟨((1409, 1312,
    -5540), (-5680, -65, -1460), (-388, 5716, 1255)), 4, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0229 : BasePool := (.leaf ⟨((4279, -3400,
    -2128), (2872, 425, 5096), (-2800, -4760, 1975)), 4, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0230 : BasePool := (.node gPool2p43_pool43Part0228
    gPool2p43_pool43Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0231 : BasePool := (.leaf ⟨((-2215, -740,
    5380), (3524, 4225, 2032), (-4132, 4000, -1151)), 4, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0232 : BasePool := (.leaf ⟨((5159, -2420, -1388),
    (2612, 5215, 616), (980, -1160, 5665)), 4, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0233 : BasePool := (.node gPool2p43_pool43Part0231
    gPool2p43_pool43Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0234 : BasePool := (.node gPool2p43_pool43Part0230
    gPool2p43_pool43Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0235 : BasePool := (.node gPool2p43_pool43Part0227
    gPool2p43_pool43Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0236 : BasePool := (.leaf ⟨((-5441,
    80, -2188), (-1088, -5185, 2516), (-1900, 2740, 4825)), 4, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0237 : BasePool := (.leaf ⟨((4553, 3040,
    2104), (-2720, 5015, -1360), (-2504, 80, 5303)), 4, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0238 : BasePool := (.node gPool2p43_pool43Part0236
    gPool2p43_pool43Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0239 : BasePool := (.leaf ⟨((-2945,
    -4960, -1060), (-1424, 1985, -5332), (4868, -2420, -2201)), 4, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0240 : BasePool := (.leaf ⟨((-5215,
    -140, 2680), (436, 5735, 1148), (-2648, 1220, -5089)), 4, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0241 : BasePool := (.node gPool2p43_pool43Part0239
    gPool2p43_pool43Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0242 : BasePool := (.node gPool2p43_pool43Part0238
    gPool2p43_pool43Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0243 : BasePool := (.leaf ⟨((-2593, 940, 5176), (620,
    5785,
    -740), (-5224, 220, -2657)), 4, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0244 : BasePool := (.leaf ⟨((-4841,
    -1312, -3040), (-3040, 3895, 3160), (1312, 4184, -3895)), 4, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0245 : BasePool := (.node gPool2p43_pool43Part0243
    gPool2p43_pool43Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0246 : BasePool := (.leaf ⟨((2497,
    704, -5260), (5296, -703, 2420), (-340, -5780, -935)), 4, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0247 : BasePool := (.leaf ⟨((5785, 620,
    740), (52, 4289, -4000), (-964, 3952, 4225)), 4, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0248 : BasePool := (.node gPool2p43_pool43Part0246
    gPool2p43_pool43Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0249 : BasePool := (.node gPool2p43_pool43Part0245
    gPool2p43_pool43Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0250 : BasePool := (.node gPool2p43_pool43Part0242
    gPool2p43_pool43Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0251 : BasePool := (.node gPool2p43_pool43Part0235
    gPool2p43_pool43Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0252 : BasePool := (.node gPool2p43_pool43Part0220
    gPool2p43_pool43Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0253 : BasePool := (.node gPool2p43_pool43Part0189
    gPool2p43_pool43Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0254 : BasePool := (.node gPool2p43_pool43Part0126
    gPool2p43_pool43Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0255 : BasePool := (.leaf ⟨((4441, 2012, 3260), (-380,
    -4735, 3440), (3812, -2816, -3455)),
    4, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0256 : BasePool := (.leaf ⟨((-5287, -884, 2380), (-1484,
    5537, -1240), (-2060, -1720, -5215)), 4,
    4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0257 : BasePool := (.node gPool2p43_pool43Part0255
    gPool2p43_pool43Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0258 : BasePool := (.leaf ⟨((1433, 556, -5660), (1844,
    -5567, -80), (-5380, -1760, -1535)),
    4, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0259 : BasePool := (.leaf ⟨((-5855, -172, 296), (-340,
    2329,
    -5372), (40, -5380, -2335)), 4, 6, 10,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0260 : BasePool := (.node gPool2p43_pool43Part0258
    gPool2p43_pool43Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0261 : BasePool := (.node gPool2p43_pool43Part0257
    gPool2p43_pool43Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0262 : BasePool := (.leaf ⟨((-2135, 3512, 4184), (-2680,
    3241, -4088), (-4760, -3400, 425)),
    4, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0263 : BasePool := (.leaf ⟨((-4385, -1684, 3512), (-3860,
    2585, -3580), (-520, -4988, -3041)), 4,
    6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0264 : BasePool := (.node gPool2p43_pool43Part0262
    gPool2p43_pool43Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0265 : BasePool := (.leaf ⟨((-4415, 80, 3860), (2720,
    -4097,
    3196), (2740, 4196, 3047)), 4,
    6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0266 : BasePool := (.leaf ⟨((5015, -1360, 2720), (1360,
    5695, 340), (-2720, 340, 5185)), 1, 0, 0,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0267 : BasePool := (.node gPool2p43_pool43Part0265
    gPool2p43_pool43Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0268 : BasePool := (.node gPool2p43_pool43Part0264
    gPool2p43_pool43Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0269 : BasePool := (.node gPool2p43_pool43Part0261
    gPool2p43_pool43Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0270 : BasePool := (.leaf ⟨((-4865, -1220, 3040), (-3260,
    2335, -4280), (-320,
    -5240, -2615)), 1, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0271 : BasePool := (.leaf ⟨((-5695, 1040, 940), (1360,
    3145,
    4760), (340, 4840,
    -3295)), 2, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0272 : BasePool := (.node gPool2p43_pool43Part0270
    gPool2p43_pool43Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0273 : BasePool := (.leaf ⟨((-3315, 4590, -1530), (-810,
    -2355, -5310), (-4770,
    -2790, 1965)), 0, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0274 : BasePool := (.leaf ⟨((-5185, -2380, -1360),
    (-2740,
    4415, 2720), (-80, 3040,
    -5015)), 1, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0275 : BasePool := (.node gPool2p43_pool43Part0273
    gPool2p43_pool43Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0276 : BasePool := (.node gPool2p43_pool43Part0272
    gPool2p43_pool43Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0277 : BasePool := (.leaf ⟨((3645, 1290, 4410), (2922,
    -4995, -954), (3546,
    2790, -3747)), 0, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0278 : BasePool := (.leaf ⟨((-425, 4760, -3400), (-5848,
    -425, 136), (-136, 3400,
    4777)), 4, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0279 : BasePool := (.node gPool2p43_pool43Part0277
    gPool2p43_pool43Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0280 : BasePool := (.leaf ⟨((535, -5360, -2320), (5680,
    -65,
    1460), (-1360, -2380,
    5185)), 2, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0281 : BasePool := (.leaf ⟨((-333, 5406, -2250), (5730,
    765,
    990), (1206, -2142, -5325)),
    0, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0282 : BasePool := (.node gPool2p43_pool43Part0280
    gPool2p43_pool43Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0283 : BasePool := (.node gPool2p43_pool43Part0279
    gPool2p43_pool43Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0284 : BasePool := (.node gPool2p43_pool43Part0276
    gPool2p43_pool43Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0285 : BasePool := (.node gPool2p43_pool43Part0269
    gPool2p43_pool43Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0286 : BasePool := (.leaf ⟨((4653, 654, 3510), (-3570,
    765,
    4590),
    (54, -5778, 1005)), 0, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0287 : BasePool := (.leaf ⟨((-333, -5730, 1206), (-5406,
    765, 2142), (-2250,
    -990, -5325)), 0, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0288 : BasePool := (.node gPool2p43_pool43Part0286
    gPool2p43_pool43Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0289 : BasePool := (.leaf ⟨((-819, -4758, 3330), (-3558,
    3069, 3510),
    (-4590, -1530, -3315)), 0, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0290 : BasePool := (.leaf ⟨((5303, 2504, 80), (-2104,
    4553,
    -3040), (-1360,
    2720, 5015)), 1, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0291 : BasePool := (.node gPool2p43_pool43Part0289
    gPool2p43_pool43Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0292 : BasePool := (.node gPool2p43_pool43Part0288
    gPool2p43_pool43Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0293 : BasePool := (.leaf ⟨((3041, 2888, 4100), (5000,
    -1375, -2740),
    (-388, 4916, -3175)), 1, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0294 : BasePool := (.leaf ⟨((5159, -100, -2788), (-2212,
    3425, -4216), (1700,
    4760, 2975)), 1, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0295 : BasePool := (.node gPool2p43_pool43Part0293
    gPool2p43_pool43Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0296 : BasePool := (.leaf ⟨((-1249, -4840, 3068), (-4568,
    -1055, -3524),
    (3460, -3140, -3545)), 1, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0297 : BasePool := (.leaf ⟨((-1433, 2980, -4844), (700,
    -4865, -3200),
    (-5644, -1360, 833)), 1, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0298 : BasePool := (.node gPool2p43_pool43Part0296
    gPool2p43_pool43Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0299 : BasePool := (.node gPool2p43_pool43Part0295
    gPool2p43_pool43Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0300 : BasePool := (.node gPool2p43_pool43Part0292
    gPool2p43_pool43Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0301 : BasePool := (.leaf ⟨((-3785, -1760, 4120),
    (2656, -5225, 208), (3608, 2000, 4169)), 1, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0302 : BasePool := (.leaf ⟨((4199, 1820, 3668), (3332,
    1535, -4576), (-2380, 5360, 65)), 1, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0303 : BasePool := (.node gPool2p43_pool43Part0301
    gPool2p43_pool43Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0304 : BasePool := (.leaf ⟨((1055, -4840, 3140), (4568,
    -1249, -3460), (3524, 3068, 3545)), 1, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0305 : BasePool := (.leaf ⟨((4769, 2408, 2420), (-3400,
    2975,
    3740), (308, -4444, 3815)), 1, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0306 : BasePool := (.node gPool2p43_pool43Part0304
    gPool2p43_pool43Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0307 : BasePool := (.node gPool2p43_pool43Part0303
    gPool2p43_pool43Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0308 : BasePool := (.leaf ⟨((935, 2420, -5260), (1292,
    -5281, -2200), (-5644, -808, -1375)), 1, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0309 : BasePool := (.leaf ⟨((-3017, 544, 5000), (4256,
    3383,
    2200), (-2680, 4760, -2135)), 2, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0310 : BasePool := (.node gPool2p43_pool43Part0308
    gPool2p43_pool43Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0311 : BasePool := (.leaf ⟨((2977, -1064, 4940), (1064,
    -5473, -1820), (4940, 1820, -2585)), 2, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0312 : BasePool := (.leaf ⟨((-3895, -3160, 3040), (88,
    4009,
    4280), (-4384, 2888, -2615)), 2, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0313 : BasePool := (.node gPool2p43_pool43Part0311
    gPool2p43_pool43Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0314 : BasePool := (.node gPool2p43_pool43Part0310
    gPool2p43_pool43Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0315 : BasePool := (.node gPool2p43_pool43Part0307
    gPool2p43_pool43Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0316 : BasePool := (.node gPool2p43_pool43Part0300
    gPool2p43_pool43Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0317 : BasePool := (.node gPool2p43_pool43Part0285
    gPool2p43_pool43Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0318 : BasePool := (.leaf ⟨((1055, -5560, 1540), (-392,
    -1631, -5620), (5756, 908, -665)), 2, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0319 : BasePool := (.leaf ⟨((1759, -5588, -280), (-3820,
    -985, -4340), (4088, 1484, -3935)), 2, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0320 : BasePool := (.node gPool2p43_pool43Part0318
    gPool2p43_pool43Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0321 : BasePool := (.leaf ⟨((-3017, -5000, -544), (-2680,
    2135, -4760), (4256, -2200, -3383)), 2, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0322 : BasePool := (.leaf ⟨((2177, 5360, 964), (2240, 65,
    -5420), (-4964, 2380, -2023)), 2, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0323 : BasePool := (.node gPool2p43_pool43Part0321
    gPool2p43_pool43Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0324 : BasePool := (.node gPool2p43_pool43Part0320
    gPool2p43_pool43Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0325 : BasePool := (.leaf ⟨((4279, 2800, -2872), (2128,
    1975, 5096), (3400, -4760, 425)), 2, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0326 : BasePool := (.leaf ⟨((3745, 1612, -4216), (-4340,
    2791, -2788), (1240, 4900, 2975)), 2, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0327 : BasePool := (.node gPool2p43_pool43Part0325
    gPool2p43_pool43Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0328 : BasePool := (.leaf ⟨((-1055, 5464, -1852), (-3560,
    865, 4580), (4540, 1948, 3161)), 2, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0329 : BasePool := (.leaf ⟨((3545, 4660, -340), (4588,
    -3391, 1360), (884, -1088, -5695)), 3, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0330 : BasePool := (.node gPool2p43_pool43Part0328
    gPool2p43_pool43Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0331 : BasePool := (.node gPool2p43_pool43Part0327
    gPool2p43_pool43Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0332 : BasePool := (.node gPool2p43_pool43Part0324
    gPool2p43_pool43Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0333 : BasePool := (.leaf ⟨((-1025, -5500, -1760),
    (-4708,
    1831, -2980), (3344, 892, -4735)), 3, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0334 : BasePool := (.leaf ⟨((-4735, -380, 3440), (2012,
    4441, 3260), (-2816, 3812, -3455)), 3, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0335 : BasePool := (.node gPool2p43_pool43Part0333
    gPool2p43_pool43Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0336 : BasePool := (.leaf ⟨((4199, -3668, 1820), (2380,
    65,
    -5360), (3332, 4576, 1535)), 3, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0337 : BasePool := (.leaf ⟨((-2657, -220, 5224), (-740,
    -5785, -620), (5176, -940, 2593)), 3, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0338 : BasePool := (.node gPool2p43_pool43Part0336
    gPool2p43_pool43Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0339 : BasePool := (.node gPool2p43_pool43Part0335
    gPool2p43_pool43Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0340 : BasePool := (.leaf ⟨((3175, 3260, 3700), (4924,
    -2335, -2168), (268, 4280, -4001)), 3, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0341 : BasePool := (.leaf ⟨((-1601, 5420, -1568), (-5068,
    -665, 2876), (2480, 2140, 4865)), 3, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0342 : BasePool := (.node gPool2p43_pool43Part0340
    gPool2p43_pool43Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0343 : BasePool := (.leaf ⟨((4903, 380, 3196), (-2140,
    4735,
    2720), (-2404, -3440, 4097)), 3, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0344 : BasePool := (.leaf ⟨((-3479, -4720, -128), (3472,
    -2665, 3904), (-3200, 2240, 4375)), 3, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0345 : BasePool := (.node gPool2p43_pool43Part0343
    gPool2p43_pool43Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0346 : BasePool := (.node gPool2p43_pool43Part0342
    gPool2p43_pool43Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0347 : BasePool := (.node gPool2p43_pool43Part0339
    gPool2p43_pool43Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0348 : BasePool := (.node gPool2p43_pool43Part0332
    gPool2p43_pool43Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0349 : BasePool := (.leaf ⟨((5015, -2384, -1888), (-1360,
    -5015, 2720), (-2720,
    -1888, -4841)), 3, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0350 : BasePool := (.leaf ⟨((5185, 2240, 1580), (1904,
    -5375, 1372), (1972, -700,
    -5479)), 4, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0351 : BasePool := (.node gPool2p43_pool43Part0349
    gPool2p43_pool43Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0352 : BasePool := (.leaf ⟨((3871, -2728, -3460), (-1240,
    3745, -4340), (4228,
    3596, 1895)), 4, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0353 : BasePool := (.leaf ⟨((-665, 5420, -2140), (-5068,
    -1601, -2480), (-2876, 1568,
    4865)), 4, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0354 : BasePool := (.node gPool2p43_pool43Part0352
    gPool2p43_pool43Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0355 : BasePool := (.node gPool2p43_pool43Part0351
    gPool2p43_pool43Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0356 : BasePool := (.leaf ⟨((-2839, -4448, 2560), (2720,
    -3785, -3560),
    (4352, -536, 3895)), 4, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0357 : BasePool := (.leaf ⟨((5695, 340, 1360), (340,
    5185,
    -2720), (-1360,
    2720, 5015)), 1, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0358 : BasePool := (.node gPool2p43_pool43Part0356
    gPool2p43_pool43Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0359 : BasePool := (.leaf ⟨((4385, 3860, -520), (-3820,
    4415, 560), (760, -80,
    5815)), 1, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0360 : BasePool := (.leaf ⟨((-4865, 2140, 2480), (-700,
    -5017, 2956), (3200, 2156, 4417)),
    2, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0361 : BasePool := (.node gPool2p43_pool43Part0359
    gPool2p43_pool43Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0362 : BasePool := (.node gPool2p43_pool43Part0358
    gPool2p43_pool43Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0363 : BasePool := (.node gPool2p43_pool43Part0355
    gPool2p43_pool43Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0364 : BasePool := (.leaf ⟨((1955, 782, 5474), (-3910,
    4301,
    782), (-3910,
    -3910, 1955)), 1, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0365 : BasePool := (.leaf ⟨((-851, -3818, 4370), (782,
    4301,
    3910), (-5750, 1150,
    -115)), 2, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0366 : BasePool := (.node gPool2p43_pool43Part0364
    gPool2p43_pool43Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0367 : BasePool := (.leaf ⟨((1357, 1610, -5474), (5474,
    -1955, 782), (-1610, -5290,
    -1955)), 3, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0368 : BasePool := (.leaf ⟨((1921, 4828, 2720), (-5372,
    2329, -340), (-1360, -2380, 5185)),
    2, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0369 : BasePool := (.node gPool2p43_pool43Part0367
    gPool2p43_pool43Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0370 : BasePool := (.node gPool2p43_pool43Part0366
    gPool2p43_pool43Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0371 : BasePool := (.leaf ⟨((-3059, -1610, 4738), (-4370,
    3565, -1610), (-2438,
    -4370, -3059)), 1, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0372 : BasePool := (.leaf ⟨((-3785, 2720, 3560), (-2240,
    -5185, 1580), (3880, -340,
    4385)), 4, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0373 : BasePool := (.node gPool2p43_pool43Part0371
    gPool2p43_pool43Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0374 : BasePool := (.leaf ⟨((3197, 1610, -4646), (2254,
    -5405, -322), (-4370,
    -1610, -3565)), 2, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0375 : BasePool := (.leaf ⟨((-3197, -4370, -2254),
    (-4646,
    3565, -322), (1610, 1610,
    -5405)), 2, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0376 : BasePool := (.node gPool2p43_pool43Part0374
    gPool2p43_pool43Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0377 : BasePool := (.node gPool2p43_pool43Part0373
    gPool2p43_pool43Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0378 : BasePool := (.node gPool2p43_pool43Part0370
    gPool2p43_pool43Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0379 : BasePool := (.node gPool2p43_pool43Part0363
    gPool2p43_pool43Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0380 : BasePool := (.node gPool2p43_pool43Part0348
    gPool2p43_pool43Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0381 : BasePool := (.node gPool2p43_pool43Part0317
    gPool2p43_pool43Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0382 : BasePool := (.leaf ⟨((-3315, 3330,
    3510), (-2754, -4797, 1950), (3978, -546, 4275)), 0, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0383 : BasePool := (.leaf ⟨((1921, 4828, -2720),
    (-5372, 2329, 340), (1360, 2380, 5185)), 1, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0384 : BasePool := (.node gPool2p43_pool43Part0382
    gPool2p43_pool43Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0385 : BasePool := (.leaf ⟨((425, 760, 5800),
    (-4760, 3425, -100), (-3400, -4700, 865)), 4, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0386 : BasePool := (.leaf ⟨((-2637, -2790, 4434), (3834,
    2355, 3762), (-3570, 4590, 765)), 0, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0387 : BasePool := (.node gPool2p43_pool43Part0385
    gPool2p43_pool43Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0388 : BasePool := (.node gPool2p43_pool43Part0384
    gPool2p43_pool43Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0389 : BasePool := (.leaf ⟨((-3315, 4770, 810),
    (-2754, -1053, -5070), (-3978, -3246, 2835)), 0, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0390 : BasePool := (.leaf ⟨((-2239, 4340, 3248),
    (3052, -1895, 4636), (4480, 3460, -1535)), 1, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0391 : BasePool := (.node gPool2p43_pool43Part0389
    gPool2p43_pool43Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0392 : BasePool := (.leaf ⟨((2201, -3820,
    -3868), (2732, 4385, -2776), (4700, -760, 3425)), 1, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0393 : BasePool := (.leaf ⟨((-5185, -2740, 80),
    (2516, -4825, -2188), (1088, -1900, 5441)), 1, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0394 : BasePool := (.node gPool2p43_pool43Part0392
    gPool2p43_pool43Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0395 : BasePool := (.node gPool2p43_pool43Part0391
    gPool2p43_pool43Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0396 : BasePool := (.node gPool2p43_pool43Part0388
    gPool2p43_pool43Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0397 : BasePool := (.leaf ⟨((-287, 700, 5816), (-4100,
    4135,
    -700), (-4184, -4100, 287)), 2, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0398 : BasePool := (.leaf ⟨((535,
    -1360, -5680), (2896, 5015, -928), (5072, -2720, 1129)), 4, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0399 : BasePool := (.node gPool2p43_pool43Part0397
    gPool2p43_pool43Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0400 : BasePool := (.leaf ⟨((2205,
    4590, -2910), (5346, -2397, 270), (-978, -2754, -5085)), 0, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0401 : BasePool := (.leaf ⟨((289, 5320,
    2452), (-952, 2465, -5236), (-5780, -140, 985)), 1, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0402 : BasePool := (.node gPool2p43_pool43Part0400
    gPool2p43_pool43Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0403 : BasePool := (.node gPool2p43_pool43Part0399
    gPool2p43_pool43Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0404 : BasePool := (.leaf ⟨((-3785, 4120, 1760), (-3608,
    -4169, 2000), (2656, 208, 5225)), 2, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0405 : BasePool := (.leaf ⟨((-4063, 2284, -3560), (-2516,
    2663, 4580), (3400, 4700, -865)), 4, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0406 : BasePool := (.node gPool2p43_pool43Part0404
    gPool2p43_pool43Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0407 : BasePool := (.leaf ⟨((-1825, 4760, -2900), (5240,
    425, -2600), (-1900, -3400, -4385)), 2, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0408 : BasePool := (.leaf ⟨((-2465, -2380, 4760), (-140,
    -5215, -2680), (5320, -1240, 2135)), 4, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0409 : BasePool := (.node gPool2p43_pool43Part0407
    gPool2p43_pool43Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0410 : BasePool := (.node gPool2p43_pool43Part0406
    gPool2p43_pool43Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0411 : BasePool := (.node gPool2p43_pool43Part0403
    gPool2p43_pool43Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0412 : BasePool := (.node gPool2p43_pool43Part0396
    gPool2p43_pool43Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0413 : BasePool := (.leaf ⟨((4995, -2790, -1290), (-954,
    -3747, 4410), (-2922, -3546,
    -3645)), 0, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0414 : BasePool := (.leaf ⟨((-1895, 3460, 4340), (340,
    -4505, 3740), (5540, 1460, 1255)),
    2, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0415 : BasePool := (.node gPool2p43_pool43Part0413
    gPool2p43_pool43Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0416 : BasePool := (.leaf ⟨((-385, -2000, -5500), (-2000,
    5225, -1760), (5500, 1760,
    -1025)), 3, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0417 : BasePool := (.leaf ⟨((-5665, -1160, -980), (-1480,
    5065, 2560), (340, 2720,
    -5185)), 4, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0418 : BasePool := (.node gPool2p43_pool43Part0416
    gPool2p43_pool43Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0419 : BasePool := (.node gPool2p43_pool43Part0415
    gPool2p43_pool43Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0420 : BasePool := (.leaf ⟨((-4947, 1530, -2754), (2646,
    -765, -5178),
    (-1710, -5610, -45)), 0, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0421 : BasePool := (.leaf ⟨((1341, -4770, -3138), (3330,
    -1965, 4410),
    (-4638, -2790, 2259)), 0, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0422 : BasePool := (.node gPool2p43_pool43Part0420
    gPool2p43_pool43Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0423 : BasePool := (.leaf ⟨((3267, -3906, -2910), (-4050,
    -4125,
    990), (-2706, 1458, -4995)), 0, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0424 : BasePool := (.leaf ⟨((-2273, -4760, 2564), (5320,
    -2465, 140),
    (964, 2380, 5273)), 2, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0425 : BasePool := (.node gPool2p43_pool43Part0423
    gPool2p43_pool43Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0426 : BasePool := (.node gPool2p43_pool43Part0422
    gPool2p43_pool43Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0427 : BasePool := (.node gPool2p43_pool43Part0419
    gPool2p43_pool43Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0428 : BasePool := (.leaf ⟨((551, -2380, 5332), (5068,
    -2465, -1624), (2900, 4760, 1825)), 2, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0429 : BasePool := (.leaf ⟨((-4375, -3200, 2240), (-3712,
    2359,
    -3880), (1216, -4312, -3785)), 3, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0430 : BasePool := (.node gPool2p43_pool43Part0428
    gPool2p43_pool43Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0431 : BasePool := (.leaf ⟨((-3785, 3560, -2720), (-536,
    -3895, -4352), (-4448, -2560, 2839)), 3, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0432 : BasePool := (.leaf ⟨((-1025, 3344, 4708), (1760,
    4735,
    -2980), (-5500, 892, -1831)), 3, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0433 : BasePool := (.node gPool2p43_pool43Part0431
    gPool2p43_pool43Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0434 : BasePool := (.node gPool2p43_pool43Part0430
    gPool2p43_pool43Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0435 : BasePool := (.leaf ⟨((415, 1880, -5540),
    (1480, -5407, -1724), (-5660, -1276, -857)), 3, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0436 : BasePool := (.leaf ⟨((-1855, 2416, 5012),
    (3040, 4865, -1220), (-4660, 2212, -2791)), 3, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0437 : BasePool := (.node gPool2p43_pool43Part0435
    gPool2p43_pool43Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0438 : BasePool := (.leaf ⟨((-2663, -2284,
    4700), (-2516, -4063, -3400), (4580, -3560, 865)), 4, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0439 : BasePool := (.leaf ⟨((3745, -4216,
    -1612), (-1240, -2975, 4900), (-4340, -2788, -2791)), 4, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0440 : BasePool := (.node gPool2p43_pool43Part0438
    gPool2p43_pool43Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0441 : BasePool := (.node gPool2p43_pool43Part0437
    gPool2p43_pool43Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0442 : BasePool := (.node gPool2p43_pool43Part0434
    gPool2p43_pool43Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0443 : BasePool := (.node gPool2p43_pool43Part0427
    gPool2p43_pool43Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0444 : BasePool := (.node gPool2p43_pool43Part0412
    gPool2p43_pool43Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0445 : BasePool := (.leaf ⟨((865, -100, 5800), (4700,
    -3425,
    -760), (3400, 4760, -425)), 3, 0, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0446 : BasePool := (.leaf ⟨((-385, 2000, 5500), (2000,
    5225,
    -1760), (-5500, 1760, -1025)), 2, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0447 : BasePool := (.node gPool2p43_pool43Part0445
    gPool2p43_pool43Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0448 : BasePool := (.leaf ⟨((573, -3150, 4914), (4914,
    2925,
    1302), (-3150, 3990, 2925)), 0, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0449 : BasePool := (.leaf ⟨((-45, 5610, -1710), (-1194,
    -1683, -5490), (-5742, 306, 1155)), 0, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0450 : BasePool := (.node gPool2p43_pool43Part0448
    gPool2p43_pool43Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0451 : BasePool := (.node gPool2p43_pool43Part0447
    gPool2p43_pool43Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0452 : BasePool := (.leaf ⟨((2215, -2980, 4540), (5372,
    1921, -1360), (-796, 4672, 3455)), 3, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0453 : BasePool := (.leaf ⟨((1855, 2560, 4940), (3040,
    3895,
    -3160), (-4660, 3560, -95)), 2, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0454 : BasePool := (.node gPool2p43_pool43Part0452
    gPool2p43_pool43Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0455 : BasePool := (.leaf ⟨((-935, 4420, 3740), (548,
    3839,
    -4400), (-5764, -352, -1025)), 2, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0456 : BasePool := (.leaf ⟨((3391, -1088, -4660), (-1360,
    -5695, 340), (-4588, 884, -3545)), 2, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0457 : BasePool := (.node gPool2p43_pool43Part0455
    gPool2p43_pool43Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0458 : BasePool := (.node gPool2p43_pool43Part0454
    gPool2p43_pool43Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0459 : BasePool := (.node gPool2p43_pool43Part0451
    gPool2p43_pool43Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0460 : BasePool := (.leaf ⟨((-115, 3910, 4370), (-5198,
    1955, -1886), (-2714, -3910, 3427)), 3, 3,
    2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0461 : BasePool := (.leaf ⟨((-935, -4420, -3740), (5260,
    935, -2420), (2420, -3740, 3815)), 3, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0462 : BasePool := (.node gPool2p43_pool43Part0460
    gPool2p43_pool43Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0463 : BasePool := (.leaf ⟨((-45, -5610, 1710), (1194,
    -1683, -5490), (5742, 306, 1155)), 0, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0464 : BasePool := (.leaf ⟨((-457, 3640, -4576), (-3640,
    3415, 3080), (4576, 3080, 1993)), 3, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0465 : BasePool := (.node gPool2p43_pool43Part0463
    gPool2p43_pool43Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0466 : BasePool := (.node gPool2p43_pool43Part0462
    gPool2p43_pool43Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0467 : BasePool := (.leaf ⟨((-4225, -2756, -2992), (3740,
    -935, -4420), (1600, -5092, 2431)), 3, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0468 : BasePool := (.leaf ⟨((3047, 2740, -4196), (3860,
    -4415, -80), (-3196, -2720, -4097)), 4, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0469 : BasePool := (.node gPool2p43_pool43Part0467
    gPool2p43_pool43Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0470 : BasePool := (.leaf ⟨((-5635, -230, 1610), (-1426,
    -2093, -5290), (782, -5474, 1955)), 3, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0471 : BasePool := (.leaf ⟨((1921, -4828, 2720), (5372,
    2329, 340), (-1360, 2380, 5185)), 4, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0472 : BasePool := (.node gPool2p43_pool43Part0470
    gPool2p43_pool43Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0473 : BasePool := (.node gPool2p43_pool43Part0469
    gPool2p43_pool43Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0474 : BasePool := (.node gPool2p43_pool43Part0466
    gPool2p43_pool43Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0475 : BasePool := (.node gPool2p43_pool43Part0459
    gPool2p43_pool43Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0476 : BasePool := (.leaf ⟨((425, -760, -5800), (4760,
    3425,
    -100), (3400, -4700,
    865)), 1, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0477 : BasePool := (.leaf ⟨((2205, -4590, 2910), (-5346,
    -2397, 270), (978, -2754, -5085)),
    0, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0478 : BasePool := (.node gPool2p43_pool43Part0476
    gPool2p43_pool43Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0479 : BasePool := (.leaf ⟨((45, -5310, 2490), (4734,
    -1437,
    -3150), (3462, 2034, 4275)),
    0, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0480 : BasePool := (.leaf ⟨((3871, 2728, 3460), (1240,
    3745,
    -4340), (-4228, 3596, 1895)), 1, 1, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0481 : BasePool := (.node gPool2p43_pool43Part0479
    gPool2p43_pool43Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0482 : BasePool := (.node gPool2p43_pool43Part0478
    gPool2p43_pool43Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0483 : BasePool := (.leaf ⟨((991, -5780, 88), (5588, 935,
    -1516), (1480, 340, 5665)), 1, 2,
    3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0484 : BasePool := (.leaf ⟨((5471, 2060, -472), (-1972,
    4505, -3196), (-760, 3140, 4895)), 1, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0485 : BasePool := (.node gPool2p43_pool43Part0483
    gPool2p43_pool43Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0486 : BasePool := (.leaf ⟨((-2527, -4564, 2680), (5164,
    -2777, 140), (1160, 2420, 5215)), 2, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0487 : BasePool := (.leaf ⟨((-2777, -5164, 140), (4564,
    -2527, -2680), (2420, -1160, 5215)), 4, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0488 : BasePool := (.node gPool2p43_pool43Part0486
    gPool2p43_pool43Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0489 : BasePool := (.node gPool2p43_pool43Part0485
    gPool2p43_pool43Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0490 : BasePool := (.node gPool2p43_pool43Part0482
    gPool2p43_pool43Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0491 : BasePool := (.leaf ⟨((-289, 5780, -952), (340,
    -935,
    -5780), (-5848, -340, -289)), 1,
    2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0492 : BasePool := (.leaf ⟨((-4135, -1900, -3700), (-700,
    -4825, 3260), (-4100, 2740, 3175)), 1, 0, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0493 : BasePool := (.node gPool2p43_pool43Part0491
    gPool2p43_pool43Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0494 : BasePool := (.leaf ⟨((1965, 630, -5490), (5526,
    -243,
    1950), (-18, -5826, -675)), 0, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0495 : BasePool := (.leaf ⟨((1225, 4352, -3736), (-3200,
    3689, 3248), (4760, 1360, 3145)), 4, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0496 : BasePool := (.node gPool2p43_pool43Part0494
    gPool2p43_pool43Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0497 : BasePool := (.node gPool2p43_pool43Part0493
    gPool2p43_pool43Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0498 : BasePool := (.leaf ⟨((2465, -2380, -4760), (5236,
    2023, 1700), (952, -4964, 2975)), 2, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0499 : BasePool := (.leaf ⟨((5015, -2480, 1760), (2992,
    4631, -2000), (-544, 2608, 5225)), 3, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0500 : BasePool := (.node gPool2p43_pool43Part0498
    gPool2p43_pool43Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0501 : BasePool := (.leaf ⟨((-3145, -1360, -4760),
    (-4624,
    -1207, 3400), (-1768, 5576, -425)), 2, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0502 : BasePool := (.leaf ⟨((-2585, 5260, 220), (2356,
    1375,
    -5192), (-4708, -2200, -2719)), 1, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0503 : BasePool := (.node gPool2p43_pool43Part0501
    gPool2p43_pool43Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0504 : BasePool := (.node gPool2p43_pool43Part0500
    gPool2p43_pool43Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0505 : BasePool := (.node gPool2p43_pool43Part0497
    gPool2p43_pool43Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0506 : BasePool := (.node gPool2p43_pool43Part0490
    gPool2p43_pool43Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0507 : BasePool := (.node gPool2p43_pool43Part0475
    gPool2p43_pool43Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0508 : BasePool := (.node gPool2p43_pool43Part0444
    gPool2p43_pool43Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0509 : BasePool := (.node gPool2p43_pool43Part0381
    gPool2p43_pool43Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p43_pool43Part0510 : BasePool := (.node gPool2p43_pool43Part0254
    gPool2p43_pool43Part0509)

/-- Generated certificate root. -/
noncomputable def pool43 : BasePool := gPool2p43_pool43Part0510

theorem pool43_ok : poolValid 17 23 dirs17 dirs23 pool43 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
