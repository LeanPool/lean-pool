/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p44 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool44` for the quad geo pool2p44 case. -/
noncomputable abbrev gPool2p44_pool44_part_0000 : BasePool := (.leaf ⟨((3415, 3640, -3080), (-3976,
    4265, 632), (2632, 1720, 4951)), 1, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0001 : BasePool := (.leaf ⟨((-3145, 3560, 3440), (4760,
    1055,
    3260), (1360, 4540, -3455)), 1, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0002 : BasePool := (.node gPool2p44_pool44_part_0000
    gPool2p44_pool44_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0003 : BasePool := (.leaf ⟨((3545, 3140, -3460), (-340,
    4505,
    3740), (4660, -2060, 2905)), 1, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0004 : BasePool := (.leaf ⟨((935, -3020, -4940), (-3740,
    -4135,
    1820), (-4420, 2860, -2585)), 4, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0005 : BasePool := (.node gPool2p44_pool44_part_0003
    gPool2p44_pool44_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0006 : BasePool := (.node gPool2p44_pool44_part_0002
    gPool2p44_pool44_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0007 : BasePool := (.leaf ⟨((-3647, -4340, 1504),
    (-940, 2585, 5180), (-4496, 2980, -2303)), 1, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0008 : BasePool := (.leaf ⟨((3175, -4916, 388), (-2740,
    -1375, 5000), (-4100, -2888, -3041)), 1, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0009 : BasePool := (.node gPool2p44_pool44_part_0007
    gPool2p44_pool44_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0010 : BasePool := (.leaf ⟨((-5015, -2720, 1360),
    (3040, -4553, 2104), (80, 2504, 5303)), 1, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0011 : BasePool := (.leaf ⟨((-1865, -5360, 1480), (4400,
    -2377, -3064), (3400, 136, 4777)), 1, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0012 : BasePool := (.node gPool2p44_pool44_part_0010
    gPool2p44_pool44_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0013 : BasePool := (.node gPool2p44_pool44_part_0009
    gPool2p44_pool44_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0014 : BasePool := (.node gPool2p44_pool44_part_0006
    gPool2p44_pool44_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0015 : BasePool := (.leaf ⟨((353,
    -5596, 1720), (-796, -1753, -5540), (5800, 100, -865)), 2, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0016 : BasePool := (.leaf ⟨((4097, -1540,
    3904), (3740, 3815, -2420), (-1904, 4180, 3647)), 2, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0017 : BasePool := (.node gPool2p44_pool44_part_0015
    gPool2p44_pool44_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0018 : BasePool := (.leaf ⟨((4505, 1460,
    3460), (2516, -5185, -1088), (2788, 2320, -4609)), 2, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0019 : BasePool := (.leaf ⟨((-4225, -2032,
    -3524), (4000, -1151, -4132), (740, -5380, 2215)), 2, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0020 : BasePool := (.node gPool2p44_pool44_part_0018
    gPool2p44_pool44_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0021 : BasePool := (.node gPool2p44_pool44_part_0017
    gPool2p44_pool44_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0022 : BasePool := (.leaf ⟨((5695, -1360, 340), (544,
    3455,
    4708), (-1292, -4540, 3481)), 3, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0023 : BasePool := (.leaf ⟨((-1055,
    -5764, -248), (4540, -985, 3580), (-3560, 452, 4639)), 3, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0024 : BasePool := (.node gPool2p44_pool44_part_0022
    gPool2p44_pool44_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0025 : BasePool := (.leaf ⟨((-4063,
    1816, 3820), (4216, 1313, 3860), (340, 5420, -2215)), 4, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0026 : BasePool := (.leaf ⟨((-95, 3160,
    -4940), (3560, -3895, -2560), (-4660, -3040, -1855)), 1, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0027 : BasePool := (.node gPool2p44_pool44_part_0025
    gPool2p44_pool44_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0028 : BasePool := (.node gPool2p44_pool44_part_0024
    gPool2p44_pool44_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0029 : BasePool := (.node gPool2p44_pool44_part_0021
    gPool2p44_pool44_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0030 : BasePool := (.node gPool2p44_pool44_part_0014
    gPool2p44_pool44_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0031 : BasePool := (.leaf ⟨((935, 5260, -2420), (-4420,
    -935, -3740), (-3740, 2420, 3815)), 4, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0032 : BasePool := (.leaf ⟨((425, -4760, 3400), (4184,
    -2135, -3512), (4088, 2680, 3241)), 4, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0033 : BasePool := (.node gPool2p44_pool44_part_0031
    gPool2p44_pool44_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0034 : BasePool := (.leaf ⟨((-3455, -796, -4672), (4540,
    -2215, -2980), (-1360, -5372, 1921)), 4, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0035 : BasePool := (.leaf ⟨((-4265, -3640, -1720), (3976,
    -3415, -2632), (632, -3080, 4951)), 4, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0036 : BasePool := (.node gPool2p44_pool44_part_0034
    gPool2p44_pool44_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0037 : BasePool := (.node gPool2p44_pool44_part_0033
    gPool2p44_pool44_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0038 : BasePool := (.leaf ⟨((865, 1720, -5540), (3560,
    4265,
    1880), (4580, -3640, -415)), 1, 0, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0039 : BasePool := (.leaf ⟨((-703, -5296, 2420), (-704,
    2497, 5260), (-5780, 340, -935)), 1, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0040 : BasePool := (.node gPool2p44_pool44_part_0038
    gPool2p44_pool44_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0041 : BasePool := (.leaf ⟨((-1055, 4540, -3560), (1852,
    -3161, -4580), (-5464, -1948, -865)), 1, 4, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0042 : BasePool := (.leaf ⟨((3295, 4372, 2104), (-340,
    -2329, 5372), (4840, -3140, -1055)), 1, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0043 : BasePool := (.node gPool2p44_pool44_part_0041
    gPool2p44_pool44_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0044 : BasePool := (.node gPool2p44_pool44_part_0040
    gPool2p44_pool44_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0045 : BasePool := (.node gPool2p44_pool44_part_0037
    gPool2p44_pool44_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0046 : BasePool := (.leaf ⟨((-1025, 4708, -3344), (-5500,
    -1831, -892), (-1760, 2980,
    4735)), 1, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0047 : BasePool := (.leaf ⟨((865, 5800, -100), (-1720,
    353,
    5596), (5540, -796, 1753)), 2,
    6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0048 : BasePool := (.node gPool2p44_pool44_part_0046
    gPool2p44_pool44_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0049 : BasePool := (.leaf ⟨((1151, -2032, -5380), (-4000,
    -4225, 740), (-4132, 3524, -2215)),
    1, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0050 : BasePool := (.leaf ⟨((-4385, -2600, 2900), (3560,
    -4447, 1396), (1580, 2804, 4903)), 2, 6,
    11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0051 : BasePool := (.node gPool2p44_pool44_part_0049
    gPool2p44_pool44_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0052 : BasePool := (.node gPool2p44_pool44_part_0048
    gPool2p44_pool44_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0053 : BasePool := (.leaf ⟨((-3815, -4444, -308), (-3740,
    2975, 3400), (-2420, 2408,
    -4769)), 3, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0054 : BasePool := (.leaf ⟨((-1993, -3080, 4576), (-3080,
    -3415, -3640), (4576, -3640,
    -457)), 4, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0055 : BasePool := (.node gPool2p44_pool44_part_0053
    gPool2p44_pool44_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0056 : BasePool := (.leaf ⟨((5865, 0, 0), (0, 897, 5796),
    (0, -5796, 897)), 0, 5,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0057 : BasePool := (.leaf ⟨((3565, -4370, -1610), (4646,
    3197, 1610), (-322, -2254, 5405)), 1, 4, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0058 : BasePool := (.node gPool2p44_pool44_part_0056
    gPool2p44_pool44_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0059 : BasePool := (.node gPool2p44_pool44_part_0055
    gPool2p44_pool44_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0060 : BasePool := (.node gPool2p44_pool44_part_0052
    gPool2p44_pool44_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0061 : BasePool := (.node gPool2p44_pool44_part_0045
    gPool2p44_pool44_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0062 : BasePool := (.node gPool2p44_pool44_part_0030
    gPool2p44_pool44_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0063 : BasePool := (.leaf ⟨((935, -4420, 3740), (3740,
    -2431, -3808),
    (4420, 2992, 2431)), 1, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0064 : BasePool := (.leaf ⟨((1965, -5310, -1530), (2790,
    2355, -4590), (4770,
    810, 3315)), 0, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0065 : BasePool := (.node gPool2p44_pool44_part_0063
    gPool2p44_pool44_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0066 : BasePool := (.leaf ⟨((65, 5360, -2380), (-5680,
    -535,
    -1360), (-1460,
    2320, 5185)), 1, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0067 : BasePool := (.leaf ⟨((-5665, 1160, 980), (1480,
    5065,
    2560), (-340, 2720,
    -5185)), 1, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0068 : BasePool := (.node gPool2p44_pool44_part_0066
    gPool2p44_pool44_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0069 : BasePool := (.node gPool2p44_pool44_part_0065
    gPool2p44_pool44_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0070 : BasePool := (.leaf ⟨((-3175, 4100, 2740), (3700,
    4135, -1900),
    (-3260, 700, -4825)), 2, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0071 : BasePool := (.leaf ⟨((-1225, 1240, -5600), (4760,
    -2975, -1700),
    (-3200, -4900, -385)), 4, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0072 : BasePool := (.node gPool2p44_pool44_part_0070
    gPool2p44_pool44_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0073 : BasePool := (.leaf ⟨((4515, 1638, -3366), (-3690,
    2835,
    -3570), (630, 4866, 3213)), 0, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0074 : BasePool := (.leaf ⟨((5065, 2560, 1480), (2720,
    -5185, -340),
    (1160, 980, -5665)), 1, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0075 : BasePool := (.node gPool2p44_pool44_part_0073
    gPool2p44_pool44_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0076 : BasePool := (.node gPool2p44_pool44_part_0072
    gPool2p44_pool44_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0077 : BasePool := (.node gPool2p44_pool44_part_0069
    gPool2p44_pool44_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0078 : BasePool := (.leaf ⟨((5015, -2720, -1360),
    (3040, 4415, 2380), (-80, -2740, 5185)), 3, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0079 : BasePool := (.leaf ⟨((1865, -4400, -3400), (4400,
    -1025, 3740), (-3400, -3740, 2975)), 3, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0080 : BasePool := (.node gPool2p44_pool44_part_0078
    gPool2p44_pool44_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0081 : BasePool := (.leaf ⟨((669, -5742, 990), (-5742,
    -819, -870), (990, -870, -5715)), 0, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0082 : BasePool := (.leaf ⟨((5805, 654, 522), (210, 2403,
    -5346),
    (-810, 5310, 2355)), 0, 5, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0083 : BasePool := (.node gPool2p44_pool44_part_0081
    gPool2p44_pool44_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0084 : BasePool := (.node gPool2p44_pool44_part_0080
    gPool2p44_pool44_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0085 : BasePool := (.leaf ⟨((-3895, 3160, -3040), (3560,
    -95,
    -4660), (-2560, -4940, -1855)), 3, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0086 : BasePool := (.leaf ⟨((425, -5240, 2600), (-4760,
    -1825,
    -2900), (3400, -1900, -4385)), 3, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0087 : BasePool := (.node gPool2p44_pool44_part_0085
    gPool2p44_pool44_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0088 : BasePool := (.leaf ⟨((-1827, 810, -5514), (-4986,
    2355, 1998), (2490, 5310, -45)), 0, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0089 : BasePool := (.leaf ⟨((819, -5742, -870), (-5742,
    -669,
    -990), (870, 990, -5715)), 0, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0090 : BasePool := (.node gPool2p44_pool44_part_0088
    gPool2p44_pool44_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0091 : BasePool := (.node gPool2p44_pool44_part_0087
    gPool2p44_pool44_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0092 : BasePool := (.node gPool2p44_pool44_part_0084
    gPool2p44_pool44_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0093 : BasePool := (.node gPool2p44_pool44_part_0077
    gPool2p44_pool44_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0094 : BasePool := (.leaf ⟨((-5085,
    -978, -2754), (-2910, 2205, 4590), (270, 5346, -2397)), 0, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0095 : BasePool := (.leaf ⟨((3815, 2420,
    3740), (308, 4769, -3400), (-4444, 2408, 2975)), 1, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0096 : BasePool := (.node gPool2p44_pool44_part_0094
    gPool2p44_pool44_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0097 : BasePool := (.leaf ⟨((4351, -3932,
    -80), (-3140, -3545, 3460), (-2368, -2524, -4735)), 1, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0098 : BasePool := (.leaf ⟨((4777, 136, 3400),
    (-2936, 3127, 4000), (-1720, -4960, 2615)), 1, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0099 : BasePool := (.node gPool2p44_pool44_part_0097
    gPool2p44_pool44_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0100 : BasePool := (.node gPool2p44_pool44_part_0096
    gPool2p44_pool44_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0101 : BasePool := (.leaf ⟨((5033, 2744,
    -1240), (-2056, 1367, -5320), (-2200, 5000, 2135)), 1, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0102 : BasePool := (.leaf ⟨((425, 4760,
    -3400), (-1064, 3415, 4648), (5752, 280, 1111)), 1, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0103 : BasePool := (.node gPool2p44_pool44_part_0101
    gPool2p44_pool44_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0104 : BasePool := (.leaf ⟨((-5287,
    -2380, 884), (-2060, 5215, 1720), (-1484, 1240, -5537)), 1, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0105 : BasePool := (.leaf ⟨((-2023, 5420,
    -964), (-2380, 65, 5360), (4964, 2240, 2177)), 1, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0106 : BasePool := (.node gPool2p44_pool44_part_0104
    gPool2p44_pool44_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0107 : BasePool := (.node gPool2p44_pool44_part_0103
    gPool2p44_pool44_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0108 : BasePool := (.node gPool2p44_pool44_part_0100
    gPool2p44_pool44_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0109 : BasePool := (.leaf ⟨((4225, -3740, 1600), (3644,
    4505, 908), (-1808, 340, 5569)), 1, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0110 : BasePool := (.leaf ⟨((191,
    2060, -5488), (-5012, 2905, 916), (3040, 4660, 1855)), 1, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0111 : BasePool := (.node gPool2p44_pool44_part_0109
    gPool2p44_pool44_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0112 : BasePool := (.leaf ⟨((-1057,
    5420, 1976), (-4180, 665, -4060), (-3976, -2140, 3743)), 1, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0113 : BasePool := (.leaf ⟨((-5351, 1900,
    1468), (-2068, -1825, -5176), (-1220, -5240, 2335)), 1, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0114 : BasePool := (.node gPool2p44_pool44_part_0112
    gPool2p44_pool44_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0115 : BasePool := (.node gPool2p44_pool44_part_0111
    gPool2p44_pool44_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0116 : BasePool := (.leaf ⟨((-95, -3560, 4660), (-2056,
    4385, 3308), (-5492, -1580, -1319)), 1, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0117 : BasePool := (.leaf ⟨((-4225, 740, -4000), (3524,
    -2215, -4132), (-2032, -5380, 1151)), 1, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0118 : BasePool := (.node gPool2p44_pool44_part_0116
    gPool2p44_pool44_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0119 : BasePool := (.leaf ⟨((2663, 2516, 4580), (-2284,
    -4063, 3560), (4700, -3400, -865)), 1, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0120 : BasePool := (.leaf ⟨((4951, 2632, 1720), (-3080,
    3415, 3640), (632, -3976, 4265)), 1, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0121 : BasePool := (.node gPool2p44_pool44_part_0119
    gPool2p44_pool44_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0122 : BasePool := (.node gPool2p44_pool44_part_0118
    gPool2p44_pool44_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0123 : BasePool := (.node gPool2p44_pool44_part_0115
    gPool2p44_pool44_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0124 : BasePool := (.node gPool2p44_pool44_part_0108
    gPool2p44_pool44_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0125 : BasePool := (.node gPool2p44_pool44_part_0093
    gPool2p44_pool44_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0126 : BasePool := (.node gPool2p44_pool44_part_0062
    gPool2p44_pool44_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0127 : BasePool := (.leaf ⟨((-2329, 5372, -340), (-5380,
    -2335, -40), (-172,
    296, 5855)), 1, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0128 : BasePool := (.leaf ⟨((-4415, -80, -3860), (-3392,
    2881, 3820), (1844, 5108,
    -2215)), 1, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0129 : BasePool := (.node gPool2p44_pool44_part_0127
    gPool2p44_pool44_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0130 : BasePool := (.leaf ⟨((-1705, -760, -5560), (-2168,
    5449, -80), (5176,
    2032, -1865)), 1, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0131 : BasePool := (.leaf ⟨((-3689, -3248, -3200), (1360,
    3145, -4760), (4352,
    -3736, -1225)), 1, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0132 : BasePool := (.node gPool2p44_pool44_part_0130
    gPool2p44_pool44_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0133 : BasePool := (.node gPool2p44_pool44_part_0129
    gPool2p44_pool44_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0134 : BasePool := (.leaf ⟨((5215, 2632, -524), (-1720,
    2399,
    -5068), (-2060, 4660, 2905)), 1, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0135 : BasePool := (.leaf ⟨((-1705, 2168, -5176), (-760,
    -5449,
    -2032), (-5560, 80, 1865)), 1, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0136 : BasePool := (.node gPool2p44_pool44_part_0134
    gPool2p44_pool44_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0137 : BasePool := (.leaf ⟨((-4865, -320, -3260), (2800,
    2623,
    -4436), (1700, -5236, -2023)), 1, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0138 : BasePool := (.leaf ⟨((-4385, -2900, -2600), (3860,
    -2713,
    -3484), (520, -4316, 3937)), 1, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0139 : BasePool := (.node gPool2p44_pool44_part_0137
    gPool2p44_pool44_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0140 : BasePool := (.node gPool2p44_pool44_part_0136
    gPool2p44_pool44_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0141 : BasePool := (.node gPool2p44_pool44_part_0133
    gPool2p44_pool44_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0142 : BasePool := (.leaf ⟨((-65, 2860,
    -5120), (1460, 4967, 2756), (5680, -1244, -767)), 1, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0143 : BasePool := (.leaf ⟨((5471, -472, -2060),
    (-760, 4895, -3140), (1972, 3196, 4505)), 2, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0144 : BasePool := (.node gPool2p44_pool44_part_0142
    gPool2p44_pool44_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0145 : BasePool := (.leaf ⟨((-1151, 4132, -4000),
    (-5380, -2215, -740), (-2032, 3524, 4225)), 2, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0146 : BasePool := (.leaf ⟨((-3839, 4420, -352), (548,
    935, 5764), (4400, 3740, -1025)), 2, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0147 : BasePool := (.node gPool2p44_pool44_part_0145
    gPool2p44_pool44_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0148 : BasePool := (.node gPool2p44_pool44_part_0144
    gPool2p44_pool44_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0149 : BasePool := (.leaf ⟨((-703, 5780, -704),
    (-2420, -935, -5260), (-5296, -340, 2497)), 2, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0150 : BasePool := (.leaf ⟨((-3935, 3640, -2380),
    (-3304, -415, 4828), (2828, 4580, 2329)), 2, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0151 : BasePool := (.node gPool2p44_pool44_part_0149
    gPool2p44_pool44_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0152 : BasePool := (.leaf ⟨((-985, 140, -5780),
    (5236, -2465, -952), (-2452, -5320, 289)), 2, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0153 : BasePool := (.leaf ⟨((5375, 2240, 700), (-1904,
    5185, -1972), (-1372, 1580, 5479)), 2, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0154 : BasePool := (.node gPool2p44_pool44_part_0152
    gPool2p44_pool44_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0155 : BasePool := (.node gPool2p44_pool44_part_0151
    gPool2p44_pool44_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0156 : BasePool := (.node gPool2p44_pool44_part_0148
    gPool2p44_pool44_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0157 : BasePool := (.node gPool2p44_pool44_part_0141
    gPool2p44_pool44_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0158 : BasePool := (.leaf ⟨((73, -80, 5864), (-5840, 535,
    80), (-536, -5840, -73)), 2, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0159 : BasePool := (.leaf ⟨((-2881, 80,
    -5108), (-3392, -4415, 1844), (-3820, 3860, 2215)), 2, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0160 : BasePool := (.node gPool2p44_pool44_part_0158
    gPool2p44_pool44_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0161 : BasePool := (.leaf ⟨((193,
    -5024, 3020), (976, 3007, 4940), (-5780, 340, 935)), 2, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0162 : BasePool := (.leaf ⟨((1921, -3728,
    4100), (-2720, -4415, -2740), (4828, -1004, -3175)), 2, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0163 : BasePool := (.node gPool2p44_pool44_part_0161
    gPool2p44_pool44_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0164 : BasePool := (.node gPool2p44_pool44_part_0160
    gPool2p44_pool44_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0165 : BasePool := (.leaf ⟨((-2431, 1508, -5120), (-4420,
    2585, 2860), (2992, 5044, 65)), 2, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0166 : BasePool := (.leaf ⟨((4865,
    -2800, -1700), (320, -2623, 5236), (-3260, -4436, -2023)), 2, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0167 : BasePool := (.node gPool2p44_pool44_part_0165
    gPool2p44_pool44_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0168 : BasePool := (.leaf ⟨((2215, -5372, -796), (2980,
    1921, -4672), (4540, 1360, 3455)), 2, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0169 : BasePool := (.leaf ⟨((4735,
    3196, 1328), (2140, -935, -5380), (-2720, 4828, -1921)), 2, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0170 : BasePool := (.node gPool2p44_pool44_part_0168
    gPool2p44_pool44_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0171 : BasePool := (.node gPool2p44_pool44_part_0167
    gPool2p44_pool44_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0172 : BasePool := (.node gPool2p44_pool44_part_0164
    gPool2p44_pool44_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0173 : BasePool := (.leaf ⟨((-3545, 2524, 3932), (-3460,
    -4735, -80), (3140, -2368, 4351)), 2, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0174 : BasePool := (.leaf ⟨((4735, 3460, 80), (2980,
    -4007,
    -3076), (-1760, 2524, -4993)), 2, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0175 : BasePool := (.node gPool2p44_pool44_part_0173
    gPool2p44_pool44_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0176 : BasePool := (.leaf ⟨((-5705, -40, 1360), (-1064,
    3785, -4352), (-848, -4480, -3689)), 3, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0177 : BasePool := (.leaf ⟨((4375, 2240, -3200), (-3904,
    2665, -3472), (128, 4720, 3479)), 3, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0178 : BasePool := (.node gPool2p44_pool44_part_0176
    gPool2p44_pool44_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0179 : BasePool := (.node gPool2p44_pool44_part_0175
    gPool2p44_pool44_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0180 : BasePool := (.leaf ⟨((-5737, -80, -1216), (80,
    5815,
    -760), (1216, -760, -5687)), 3, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0181 : BasePool := (.leaf ⟨((2905, -3460, -3740), (-4444,
    385, -3808), (2492, 4720, -2431)), 3, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0182 : BasePool := (.node gPool2p44_pool44_part_0180
    gPool2p44_pool44_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0183 : BasePool := (.leaf ⟨((-3391, 4588, -1360), (4660,
    3545, 340), (1088, -884, -5695)), 3, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0184 : BasePool := (.leaf ⟨((-4505, 3740, 340), (-3748,
    -4511, -40), (236, -248, 5855)), 3, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0185 : BasePool := (.node gPool2p44_pool44_part_0183
    gPool2p44_pool44_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0186 : BasePool := (.node gPool2p44_pool44_part_0182
    gPool2p44_pool44_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0187 : BasePool := (.node gPool2p44_pool44_part_0179
    gPool2p44_pool44_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0188 : BasePool := (.node gPool2p44_pool44_part_0172
    gPool2p44_pool44_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0189 : BasePool := (.node gPool2p44_pool44_part_0157
    gPool2p44_pool44_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0190 : BasePool := (.leaf ⟨((5503, 896, -1820), (-1904,
    4097, -3740), (700, 4100,
    4135)), 3, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0191 : BasePool := (.leaf ⟨((833, -4844, 3200), (-5644,
    -1433, -700), (1360, -2980,
    -4865)), 3, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0192 : BasePool := (.node gPool2p44_pool44_part_0190
    gPool2p44_pool44_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0193 : BasePool := (.leaf ⟨((-5287, -884, -2380), (-884,
    -4513, 3640), (-2380,
    3640, 3935)), 3, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0194 : BasePool := (.leaf ⟨((-3905, 2156, 3808), (4340,
    1255, 3740), (560, 5308,
    -2431)), 3, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0195 : BasePool := (.node gPool2p44_pool44_part_0193
    gPool2p44_pool44_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0196 : BasePool := (.node gPool2p44_pool44_part_0192
    gPool2p44_pool44_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0197 : BasePool := (.leaf ⟨((535, -4624, 3568), (3440,
    3145,
    3560), (-4720,
    1768, 2999)), 3, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0198 : BasePool := (.leaf ⟨((4415, 3040, -2380), (560,
    3073,
    4964), (3820, -3964,
    2023)), 3, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0199 : BasePool := (.node gPool2p44_pool44_part_0197
    gPool2p44_pool44_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0200 : BasePool := (.leaf ⟨((2945, 2128, 4604), (3040,
    3521,
    -3572), (-4060, 4180,
    665)), 3, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0201 : BasePool := (.leaf ⟨((5735, -620, -1060), (-340,
    4063, -4216), (1180, 4184, 3937)),
    3, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0202 : BasePool := (.node gPool2p44_pool44_part_0200
    gPool2p44_pool44_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0203 : BasePool := (.node gPool2p44_pool44_part_0199
    gPool2p44_pool44_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0204 : BasePool := (.node gPool2p44_pool44_part_0196
    gPool2p44_pool44_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0205 : BasePool := (.leaf ⟨((-5215, -1160, 2420), (-2680,
    2527, -4564),
    (-140, -5164, -2777)), 3, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0206 : BasePool := (.leaf ⟨((-2135, 3512, -4184), (-2680,
    3241, 4088),
    (4760, 3400, 425)), 3, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0207 : BasePool := (.node gPool2p44_pool44_part_0205
    gPool2p44_pool44_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0208 : BasePool := (.leaf ⟨((-5441, -2188, 80), (-1900,
    4825, 2740),
    (-1088, 2516, -5185)), 4, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0209 : BasePool := (.leaf ⟨((5287, 2516, -340), (2516,
    -5087, 1480), (340,
    -1480, -5665)), 4, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0210 : BasePool := (.node gPool2p44_pool44_part_0208
    gPool2p44_pool44_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0211 : BasePool := (.node gPool2p44_pool44_part_0207
    gPool2p44_pool44_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0212 : BasePool := (.leaf ⟨((-3145, 1360, -4760), (-784,
    -5705,
    -1112), (-4888, 40, 3241)), 4, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0213 : BasePool := (.leaf ⟨((-1063, -980, -5684), (-980,
    -5665, 1160),
    (-5684, 1160, 863)), 4, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0214 : BasePool := (.node gPool2p44_pool44_part_0212
    gPool2p44_pool44_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0215 : BasePool := (.leaf ⟨((95, 3160, -4940), (5864,
    -95,
    52), (-52,
    -4940, -3161)), 4, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0216 : BasePool := (.leaf ⟨((-3937, 520, -4316), (-2600,
    4385, 2900), (3484, 3860,
    -2713)), 4, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0217 : BasePool := (.node gPool2p44_pool44_part_0215
    gPool2p44_pool44_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0218 : BasePool := (.node gPool2p44_pool44_part_0214
    gPool2p44_pool44_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0219 : BasePool := (.node gPool2p44_pool44_part_0211
    gPool2p44_pool44_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0220 : BasePool := (.node gPool2p44_pool44_part_0204
    gPool2p44_pool44_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0221 : BasePool := (.leaf ⟨((1409, -5540, 1312), (-388,
    1255, 5716), (-5680, -1460, -65)), 4, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0222 : BasePool := (.leaf ⟨((-4841, -3040, -1312),
    (-1312,
    3895, -4184), (3040, -3160, -3895)), 4, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0223 : BasePool := (.node gPool2p44_pool44_part_0221
    gPool2p44_pool44_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0224 : BasePool := (.leaf ⟨((-5287, 2380, -884),
    (2060, 5215, 1720), (1484, 1240, -5537)), 4, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0225 : BasePool := (.leaf ⟨((4441, 3260, 2012), (-3812,
    3455, 2816), (380, -3440, 4735)), 4, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0226 : BasePool := (.node gPool2p44_pool44_part_0224
    gPool2p44_pool44_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0227 : BasePool := (.node gPool2p44_pool44_part_0223
    gPool2p44_pool44_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0228 : BasePool := (.leaf ⟨((-4063, 3400, -2516),
    (-3560, -865, 4580), (2284, 4700, 2663)), 4, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0229 : BasePool := (.leaf ⟨((-1825, 1900, -5240), (-2068,
    -5351, -1220), (-5176, 1468, 2335)), 4, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0230 : BasePool := (.node gPool2p44_pool44_part_0228
    gPool2p44_pool44_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0231 : BasePool := (.leaf ⟨((5449, 2168, 80), (760,
    -1705, -5560), (-2032, 5176, -1865)), 4, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0232 : BasePool := (.leaf ⟨((-2431, 3808, -3740), (-4720,
    385, 3460), (2492, 4444, 2905)), 4, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0233 : BasePool := (.node gPool2p44_pool44_part_0231
    gPool2p44_pool44_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0234 : BasePool := (.node gPool2p44_pool44_part_0230
    gPool2p44_pool44_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0235 : BasePool := (.node gPool2p44_pool44_part_0227
    gPool2p44_pool44_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0236 : BasePool := (.leaf ⟨((5815, -520,
    560), (-392, -5719, -1240), (656, 1192, -5705)), 4, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0237 : BasePool := (.leaf ⟨((-289, 3052, -5000),
    (5780, -665, -740), (-952, -4964, -2975)), 4, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0238 : BasePool := (.node gPool2p44_pool44_part_0236
    gPool2p44_pool44_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0239 : BasePool := (.leaf ⟨((-2615, 5120,
    1160), (1600, -457, 5624), (5000, 2824, -1193)), 4, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0240 : BasePool := (.leaf ⟨((985, -4708, 3356),
    (-1180, 3169, 4792), (-5660, -1480, -415)), 4, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0241 : BasePool := (.node gPool2p44_pool44_part_0239
    gPool2p44_pool44_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0242 : BasePool := (.node gPool2p44_pool44_part_0238
    gPool2p44_pool44_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0243 : BasePool := (.leaf ⟨((-4415,
    3860, 80), (2740, 3047, 4196), (2720, 3196, -4097)), 4, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0244 : BasePool := (.leaf ⟨((-4865, 3040,
    -1220), (-320, -2615, -5240), (-3260, -4280, 2335)), 1, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0245 : BasePool := (.node gPool2p44_pool44_part_0243
    gPool2p44_pool44_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0246 : BasePool := (.leaf ⟨((-1025,
    3740, -4400), (-3740, 2975, 3400), (4400, 3400, 1865)), 3, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0247 : BasePool := (.leaf ⟨((385, -4900,
    3200), (-1700, 2975, 4760), (-5600, -1240, -1225)), 4, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0248 : BasePool := (.node gPool2p44_pool44_part_0246
    gPool2p44_pool44_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0249 : BasePool := (.node gPool2p44_pool44_part_0245
    gPool2p44_pool44_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0250 : BasePool := (.node gPool2p44_pool44_part_0242
    gPool2p44_pool44_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0251 : BasePool := (.node gPool2p44_pool44_part_0235
    gPool2p44_pool44_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0252 : BasePool := (.node gPool2p44_pool44_part_0220
    gPool2p44_pool44_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0253 : BasePool := (.node gPool2p44_pool44_part_0189
    gPool2p44_pool44_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0254 : BasePool := (.node gPool2p44_pool44_part_0126
    gPool2p44_pool44_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0255 : BasePool := (.leaf ⟨((243, 1950, -5526), (5826,
    -675,
    18), (-630, -5490,
    -1965)), 0, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0256 : BasePool := (.leaf ⟨((2259, 3138, 4410), (4638,
    1341,
    -3330), (-2790, 4770,
    -1965)), 0, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0257 : BasePool := (.node gPool2p44_pool44_part_0255
    gPool2p44_pool44_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0258 : BasePool := (.leaf ⟨((1341, 3138, -4770), (-4638,
    -2259, -2790), (-3330,
    4410, 1965)), 0, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0259 : BasePool := (.leaf ⟨((-2349, -3330, -4218),
    (-3330,
    4515, -1710), (4218, 1710,
    -3699)), 0, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0260 : BasePool := (.node gPool2p44_pool44_part_0258
    gPool2p44_pool44_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0261 : BasePool := (.node gPool2p44_pool44_part_0257
    gPool2p44_pool44_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0262 : BasePool := (.leaf ⟨((1395, 5082, -2574), (5610,
    -765, 1530), (990,
    -2826, -5043)), 0, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0263 : BasePool := (.leaf ⟨((-385, 2000, -5500), (2000,
    5225, 1760), (5500, -1760,
    -1025)), 1, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0264 : BasePool := (.node gPool2p44_pool44_part_0262
    gPool2p44_pool44_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0265 : BasePool := (.leaf ⟨((2585, 940, 5180), (-220,
    5785,
    -940), (-5260, 220,
    2585)), 3, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0266 : BasePool := (.leaf ⟨((-5735, 980, 740), (1060,
    5735,
    620), (-620, 740, -5785)), 4,
    0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0267 : BasePool := (.node gPool2p44_pool44_part_0265
    gPool2p44_pool44_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0268 : BasePool := (.node gPool2p44_pool44_part_0264
    gPool2p44_pool44_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0269 : BasePool := (.node gPool2p44_pool44_part_0261
    gPool2p44_pool44_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0270 : BasePool := (.leaf ⟨((675, 1950, -5490), (-1614,
    5373, 1710), (5598,
    1314, 1155)), 0, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0271 : BasePool := (.leaf ⟨((-819, 3330, -4758), (4590,
    3315, 1530), (3558, -3510,
    -3069)), 0, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0272 : BasePool := (.node gPool2p44_pool44_part_0270
    gPool2p44_pool44_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0273 : BasePool := (.leaf ⟨((243, -1950, 5526), (-5826,
    -675, 18), (630, -5490,
    -1965)), 0, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0274 : BasePool := (.leaf ⟨((-5085, -1530, -2490),
    (-2790,
    4029, 3222), (870, 3978,
    -4221)), 0, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0275 : BasePool := (.node gPool2p44_pool44_part_0273
    gPool2p44_pool44_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0276 : BasePool := (.node gPool2p44_pool44_part_0272
    gPool2p44_pool44_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0277 : BasePool := (.leaf ⟨((-675, -3222, 4854), (3510,
    -4125, -2250),
    (4650, 2646, 2403)), 0, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0278 : BasePool := (.leaf ⟨((5159, -2788, -100), (-1700,
    -2975, -4760), (2212,
    4216, -3425)), 1, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0279 : BasePool := (.node gPool2p44_pool44_part_0277
    gPool2p44_pool44_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0280 : BasePool := (.leaf ⟨((-1433, -4844, 2980), (-5644,
    833, -1360), (700,
    -3200, -4865)), 1, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0281 : BasePool := (.leaf ⟨((-3785, 4120, -1760), (-3608,
    -4169, -2000), (-2656,
    -208, 5225)), 1, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0282 : BasePool := (.node gPool2p44_pool44_part_0280
    gPool2p44_pool44_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0283 : BasePool := (.node gPool2p44_pool44_part_0279
    gPool2p44_pool44_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0284 : BasePool := (.node gPool2p44_pool44_part_0276
    gPool2p44_pool44_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0285 : BasePool := (.node gPool2p44_pool44_part_0269
    gPool2p44_pool44_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0286 : BasePool := (.leaf ⟨((-1249, 3068, -4840),
    (3460, -3545, -3140), (-4568, -3524, -1055)), 1, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0287 : BasePool := (.leaf ⟨((935, -5260, 2420),
    (-5644, -1375, -808), (1292, -2200, -5281)), 1, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0288 : BasePool := (.node gPool2p44_pool44_part_0286
    gPool2p44_pool44_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0289 : BasePool := (.leaf ⟨((4199, 3668,
    1820), (-2380, 65, 5360), (3332, -4576, 1535)), 1, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0290 : BasePool := (.leaf ⟨((3175, 3700, 3260),
    (268, -4001, 4280), (4924, -2168, -2335)), 2, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0291 : BasePool := (.node gPool2p44_pool44_part_0289
    gPool2p44_pool44_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0292 : BasePool := (.node gPool2p44_pool44_part_0288
    gPool2p44_pool44_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0293 : BasePool := (.leaf ⟨((-1025,
    -1760, -5500), (3344, -4735, 892), (-4708, -2980, 1831)), 2, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0294 : BasePool := (.leaf ⟨((-4735, 3440,
    -380), (-2816, -3455, 3812), (2012, 3260, 4441)), 2, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0295 : BasePool := (.node gPool2p44_pool44_part_0293
    gPool2p44_pool44_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0296 : BasePool := (.leaf ⟨((-1601,
    -2480, -5068), (1568, 4865, -2876), (5420, -2140, -665)), 2, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0297 : BasePool := (.leaf ⟨((-3383,
    -4760, -544), (4760, -3415, 280), (-544, -280, 5833)), 2, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0298 : BasePool := (.node gPool2p44_pool44_part_0296
    gPool2p44_pool44_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0299 : BasePool := (.node gPool2p44_pool44_part_0295
    gPool2p44_pool44_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0300 : BasePool := (.node gPool2p44_pool44_part_0292
    gPool2p44_pool44_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0301 : BasePool := (.leaf ⟨((-3479, -128, -4720), (-3200,
    4375, 2240), (3472, 3904, -2665)), 2, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0302 : BasePool := (.leaf ⟨((5015, -1888, -2384), (-2720,
    -4841, -1888), (-1360, 2720, -5015)), 2, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0303 : BasePool := (.node gPool2p44_pool44_part_0301
    gPool2p44_pool44_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0304 : BasePool := (.leaf ⟨((-3017, 5000, 544), (2680,
    2135,
    -4760), (-4256, -2200, -3383)), 3, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0305 : BasePool := (.leaf ⟨((1055, 1540, -5560), (-5756,
    665, -908), (392, 5620, 1631)), 3, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0306 : BasePool := (.node gPool2p44_pool44_part_0304
    gPool2p44_pool44_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0307 : BasePool := (.node gPool2p44_pool44_part_0303
    gPool2p44_pool44_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0308 : BasePool := (.leaf ⟨((-3017, -544, -5000), (-4256,
    3383, 2200), (2680, 4760, -2135)), 3, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0309 : BasePool := (.leaf ⟨((-193, 3124, -4960), (-3476,
    -4057, -2420), (-4720, 2860, 1985)), 3, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0310 : BasePool := (.node gPool2p44_pool44_part_0308
    gPool2p44_pool44_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0311 : BasePool := (.leaf ⟨((4279, -2872, 2800), (-3400,
    -425, 4760), (-2128, -5096, -1975)), 3, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0312 : BasePool := (.leaf ⟨((3745, -4216, 1612), (-1240,
    -2975, -4900), (4340, 2788, -2791)), 3, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0313 : BasePool := (.node gPool2p44_pool44_part_0311
    gPool2p44_pool44_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0314 : BasePool := (.node gPool2p44_pool44_part_0310
    gPool2p44_pool44_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0315 : BasePool := (.node gPool2p44_pool44_part_0307
    gPool2p44_pool44_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0316 : BasePool := (.node gPool2p44_pool44_part_0300
    gPool2p44_pool44_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0317 : BasePool := (.node gPool2p44_pool44_part_0285
    gPool2p44_pool44_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0318 : BasePool := (.leaf ⟨((3455, 1636, 4448), (3260,
    3175,
    -3700), (-3440,
    4652, 961)), 3, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0319 : BasePool := (.leaf ⟨((2585, -1820, 4940), (1820,
    5473, 1064), (-4940, 1064,
    2977)), 3, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0320 : BasePool := (.node gPool2p44_pool44_part_0318
    gPool2p44_pool44_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0321 : BasePool := (.leaf ⟨((3295, -4840, -340), (2104,
    1055, 5372), (-4372, -3140,
    2329)), 4, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0322 : BasePool := (.leaf ⟨((833, 1360, 5644), (3200,
    -4865,
    700), (4844, 2980, -1433)), 4,
    2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0323 : BasePool := (.node gPool2p44_pool44_part_0321
    gPool2p44_pool44_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0324 : BasePool := (.node gPool2p44_pool44_part_0320
    gPool2p44_pool44_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0325 : BasePool := (.leaf ⟨((5471, -1460, 1528), (-1228,
    1255, 5596), (-1720, -5540,
    865)), 4, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0326 : BasePool := (.leaf ⟨((985, 5660, -1180), (3356,
    415,
    4792), (4708, -1480, -3169)), 4,
    3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0327 : BasePool := (.node gPool2p44_pool44_part_0325
    gPool2p44_pool44_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0328 : BasePool := (.leaf ⟨((-2839, 2560, -4448), (-4352,
    -3895, 536), (-2720, 3560, 3785)),
    4, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0329 : BasePool := (.leaf ⟨((2975, -4664, 1948), (4760,
    1825, -2900), (1700, 3052, 4711)), 4, 5,
    18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0330 : BasePool := (.node gPool2p44_pool44_part_0328
    gPool2p44_pool44_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0331 : BasePool := (.node gPool2p44_pool44_part_0327
    gPool2p44_pool44_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0332 : BasePool := (.node gPool2p44_pool44_part_0324
    gPool2p44_pool44_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0333 : BasePool := (.leaf ⟨((-2465, 4172, -3304), (2380,
    4121, 3428), (4760, 100,
    -3425)), 4, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0334 : BasePool := (.leaf ⟨((-1955, 3910, 3910), (-3266,
    -4163, 2530), (4462, -1334,
    3565)), 1, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0335 : BasePool := (.node gPool2p44_pool44_part_0333
    gPool2p44_pool44_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0336 : BasePool := (.leaf ⟨((1985, -4720, -2860), (-3712,
    -3391, 3020), (-4084,
    788, -4135)), 1, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0337 : BasePool := (.leaf ⟨((4301, 3910, -782), (2530,
    -3565, -3910), (-3082, 2530,
    -4301)), 4, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0338 : BasePool := (.node gPool2p44_pool44_part_0336
    gPool2p44_pool44_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0339 : BasePool := (.node gPool2p44_pool44_part_0335
    gPool2p44_pool44_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0340 : BasePool := (.leaf ⟨((1921, 2720, 4828), (1360,
    -5185, 2380), (5372,
    340, -2329)), 3, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0341 : BasePool := (.leaf ⟨((3197, -4646, 1610), (4370,
    3565, 1610), (-2254, 322,
    5405)), 3, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0342 : BasePool := (.node gPool2p44_pool44_part_0340
    gPool2p44_pool44_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0343 : BasePool := (.leaf ⟨((-1683, -2370, -5094), (5406,
    765, -2142), (1530, -5310,
    1965)), 0, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0344 : BasePool := (.leaf ⟨((-2355, 4590, 2790), (810,
    3315,
    -4770), (-5310, -1530,
    -1965)), 0, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0345 : BasePool := (.node gPool2p44_pool44_part_0343
    gPool2p44_pool44_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0346 : BasePool := (.node gPool2p44_pool44_part_0342
    gPool2p44_pool44_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0347 : BasePool := (.node gPool2p44_pool44_part_0339
    gPool2p44_pool44_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0348 : BasePool := (.node gPool2p44_pool44_part_0332
    gPool2p44_pool44_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0349 : BasePool := (.leaf ⟨((665, -5780, 740), (-2140,
    -935, -5380), (5420, 340, -2215)), 3, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0350 : BasePool := (.leaf ⟨((1535, 3460, -4480), (5380,
    -2335,
    40), (-1760, -4120, -3785)), 3, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0351 : BasePool := (.node gPool2p44_pool44_part_0349
    gPool2p44_pool44_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0352 : BasePool := (.leaf ⟨((-2239, 3248, 4340), (-4480,
    1535,
    -3460), (-3052, -4636, 1895)), 1, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0353 : BasePool := (.leaf ⟨((4063, 340, -4216), (-3820,
    -2215,
    -3860), (-1816, 5420, -1313)), 2, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0354 : BasePool := (.node gPool2p44_pool44_part_0352
    gPool2p44_pool44_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0355 : BasePool := (.node gPool2p44_pool44_part_0351
    gPool2p44_pool44_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0356 : BasePool := (.leaf ⟨((3175, 4100, -2740),
    (-388, -3041, -5000), (-4916, 2888, -1375)), 4, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0357 : BasePool := (.leaf ⟨((-3785, -1760, 4120),
    (2720, 3383, 3944), (-3560, 4456, -1367)), 1, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0358 : BasePool := (.node gPool2p44_pool44_part_0356
    gPool2p44_pool44_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0359 : BasePool := (.leaf ⟨((5695, -1376, -268),
    (-1360, -5695, 340), (-340, -268, -5849)), 2, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0360 : BasePool := (.leaf ⟨((2205, -2910, 4590), (-978,
    -5085, -2754), (5346, 270, -2397)), 0, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0361 : BasePool := (.node gPool2p44_pool44_part_0359
    gPool2p44_pool44_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0362 : BasePool := (.node gPool2p44_pool44_part_0358
    gPool2p44_pool44_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0363 : BasePool := (.node gPool2p44_pool44_part_0355
    gPool2p44_pool44_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0364 : BasePool := (.leaf ⟨((2615,
    -3040, -4280), (-4384, -3895, 88), (-2888, 3160, -4009)), 2, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0365 : BasePool := (.leaf ⟨((-3785,
    1760, 4120), (-2656, -5225, -208), (3608, -2000, 4169)), 3, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0366 : BasePool := (.node gPool2p44_pool44_part_0364
    gPool2p44_pool44_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0367 : BasePool := (.leaf ⟨((3145,
    -4760, -1360), (3944, 3383, -2720), (2992, 544, 5015)), 2, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0368 : BasePool := (.leaf ⟨((-1395, 990,
    5610), (-5610, 765, -1530), (-990, -5730, 765)), 0, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0369 : BasePool := (.node gPool2p44_pool44_part_0367
    gPool2p44_pool44_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0370 : BasePool := (.node gPool2p44_pool44_part_0366
    gPool2p44_pool44_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0371 : BasePool := (.leaf ⟨((-4415, 3860, 80), (3820,
    4385,
    -760), (-560, -520, -5815)), 4, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0372 : BasePool := (.leaf ⟨((745,
    4960, -3040), (3040, -2945, -4060), (-4960, -1060, -2945)), 2, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0373 : BasePool := (.node gPool2p44_pool44_part_0371
    gPool2p44_pool44_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0374 : BasePool := (.leaf ⟨((4995, -1290, -2790), (2922,
    3645, 3546), (954, -4410, 3747)), 0, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0375 : BasePool := (.leaf ⟨((2355,
    -2790, 4590), (-2538, -4995, -1734), (4734, -1290, -3213)), 0, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0376 : BasePool := (.node gPool2p44_pool44_part_0374
    gPool2p44_pool44_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0377 : BasePool := (.node gPool2p44_pool44_part_0373
    gPool2p44_pool44_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0378 : BasePool := (.node gPool2p44_pool44_part_0370
    gPool2p44_pool44_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0379 : BasePool := (.node gPool2p44_pool44_part_0363
    gPool2p44_pool44_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0380 : BasePool := (.node gPool2p44_pool44_part_0348
    gPool2p44_pool44_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0381 : BasePool := (.node gPool2p44_pool44_part_0317
    gPool2p44_pool44_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0382 : BasePool := (.leaf ⟨((5043, -990, 2826), (-2574,
    1395, 5082), (-1530, -5610,
    765)), 0, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0383 : BasePool := (.leaf ⟨((3267, -2910, -3906), (-2706,
    -4995, 1458), (-4050, 990,
    -4125)), 0, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0384 : BasePool := (.node gPool2p44_pool44_part_0382
    gPool2p44_pool44_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0385 : BasePool := (.leaf ⟨((-4947, -2754, 1530), (-1710,
    -45, -5610), (2646,
    -5178, -765)), 0, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0386 : BasePool := (.leaf ⟨((1341, -3138, -4770), (4638,
    -2259, 2790), (-3330, -4410,
    1965)), 0, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0387 : BasePool := (.node gPool2p44_pool44_part_0385
    gPool2p44_pool44_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0388 : BasePool := (.node gPool2p44_pool44_part_0384
    gPool2p44_pool44_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0389 : BasePool := (.leaf ⟨((2637, -5166, -870), (-4770,
    -1965, -2790),
    (2166, 1962, -5085)), 0, 4, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0390 : BasePool := (.leaf ⟨((-3743, 4060, 1976), (2140,
    -665, 5420), (3976,
    4180, -1057)), 2, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0391 : BasePool := (.node gPool2p44_pool44_part_0389
    gPool2p44_pool44_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0392 : BasePool := (.leaf ⟨((-2401, -4132, 3400), (1820,
    -4135, -3740),
    (5032, -476, 2975)), 2, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0393 : BasePool := (.leaf ⟨((-1855, 5012, 2416), (-4660,
    -2791, 2212), (3040,
    -1220, 4865)), 2, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0394 : BasePool := (.node gPool2p44_pool44_part_0392
    gPool2p44_pool44_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0395 : BasePool := (.node gPool2p44_pool44_part_0391
    gPool2p44_pool44_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0396 : BasePool := (.node gPool2p44_pool44_part_0388
    gPool2p44_pool44_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0397 : BasePool := (.leaf ⟨((-1025, 4708, 3344), (-5500,
    -1831, 892), (1760, -2980, 4735)), 2, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0398 : BasePool := (.leaf ⟨((-4249, 940, 3932), (-3668,
    -3295,
    -3176), (1700, -4760, 2975)), 3, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0399 : BasePool := (.node gPool2p44_pool44_part_0397
    gPool2p44_pool44_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0400 : BasePool := (.leaf ⟨((-1705, 4840, 2840), (3944,
    3145,
    -2992), (-3992, 1040, -4169)), 3, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0401 : BasePool := (.leaf ⟨((-2273, 2564, -4760), (-964,
    -5273,
    -2380), (-5320, -140, 2465)), 3, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0402 : BasePool := (.node gPool2p44_pool44_part_0400
    gPool2p44_pool44_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0403 : BasePool := (.node gPool2p44_pool44_part_0399
    gPool2p44_pool44_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0404 : BasePool := (.leaf ⟨((-65, -5680, -1460),
    (1312, 1409, -5540), (5716, -388, 1255)), 3, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0405 : BasePool := (.leaf ⟨((-2663, 4700, -2284), (4580,
    865, -3560), (-2516, -3400, -4063)), 4, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0406 : BasePool := (.node gPool2p44_pool44_part_0404
    gPool2p44_pool44_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0407 : BasePool := (.leaf ⟨((-287, 5816, -700),
    (-4184, 287, 4100), (4100, 700, 4135)), 4, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0408 : BasePool := (.leaf ⟨((2335, 4280, 3260), (5240,
    -2615, -320), (1220, 3040, -4865)), 4, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0409 : BasePool := (.node gPool2p44_pool44_part_0407
    gPool2p44_pool44_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0410 : BasePool := (.node gPool2p44_pool44_part_0406
    gPool2p44_pool44_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0411 : BasePool := (.node gPool2p44_pool44_part_0403
    gPool2p44_pool44_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0412 : BasePool := (.node gPool2p44_pool44_part_0396
    gPool2p44_pool44_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0413 : BasePool := (.leaf ⟨((-4895, 2840, -1540), (760,
    -1705, -5560), (-3140, -4840, 1055)), 4, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0414 : BasePool := (.leaf ⟨((2835, -4230, -2910), (-5094,
    -2733, -990), (-642, 3006, -4995)), 0, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0415 : BasePool := (.node gPool2p44_pool44_part_0413
    gPool2p44_pool44_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0416 : BasePool := (.leaf ⟨((-1965, 5166, -1962), (4770,
    2637, 2166), (2790, -870, -5085)), 0, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0417 : BasePool := (.leaf ⟨((2215, 4540, -2980), (-796,
    3455, 4672), (5372, -1360, 1921)), 2, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0418 : BasePool := (.node gPool2p44_pool44_part_0416
    gPool2p44_pool44_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0419 : BasePool := (.node gPool2p44_pool44_part_0415
    gPool2p44_pool44_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0420 : BasePool := (.leaf ⟨((4505, 3740, 340), (-3644,
    4225,
    1808), (908, -1600, 5569)), 2, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0421 : BasePool := (.leaf ⟨((-1433, 5644, -700), (4844,
    833,
    -3200), (-2980, -1360, -4865)), 2, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0422 : BasePool := (.node gPool2p44_pool44_part_0420
    gPool2p44_pool44_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0423 : BasePool := (.leaf ⟨((-1865, -1480, -5360), (3272,
    4279, -2320), (4496, -3728, -535)), 3, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0424 : BasePool := (.leaf ⟨((1855, 4940, 2560), (-4660,
    -95,
    3560), (3040, -3160, 3895)), 3, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0425 : BasePool := (.node gPool2p44_pool44_part_0423
    gPool2p44_pool44_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0426 : BasePool := (.node gPool2p44_pool44_part_0422
    gPool2p44_pool44_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0427 : BasePool := (.node gPool2p44_pool44_part_0419
    gPool2p44_pool44_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0428 : BasePool := (.leaf ⟨((3647, -4496, -940), (1504,
    2303, -5180), (4340, 2980, 2585)), 3, 4,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0429 : BasePool := (.leaf ⟨((-115, 4370, 3910), (-2714,
    3427, -3910), (-5198, -1886, 1955)), 2, 4, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0430 : BasePool := (.node gPool2p44_pool44_part_0428
    gPool2p44_pool44_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0431 : BasePool := (.leaf ⟨((-457, -4576, 3640), (-4576,
    -1993, -3080), (3640, -3080, -3415)), 2, 1,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0432 : BasePool := (.leaf ⟨((4097, 1904, 3740), (2720,
    -5185, -340), (3196, 1972, -4505)), 1, 4, 0,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0433 : BasePool := (.node gPool2p44_pool44_part_0431
    gPool2p44_pool44_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0434 : BasePool := (.node gPool2p44_pool44_part_0430
    gPool2p44_pool44_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0435 : BasePool := (.leaf ⟨((3545, -3460, 3140), (4660,
    2905, -2060), (-340, 3740, 4505)), 1,
    0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0436 : BasePool := (.leaf ⟨((4415, 2720, -2740), (3040,
    -5015, -80), (-2380, -1360, -5185)), 1, 0, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0437 : BasePool := (.node gPool2p44_pool44_part_0435
    gPool2p44_pool44_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0438 : BasePool := (.leaf ⟨((-3745, -4340, 1240), (-4340,
    3905, 560), (-1240, -560, -5705)), 4, 0,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0439 : BasePool := (.leaf ⟨((4029, -4230, 522), (-1530,
    -765, 5610), (-3978, -3990, -1629)), 0, 2, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0440 : BasePool := (.node gPool2p44_pool44_part_0438
    gPool2p44_pool44_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0441 : BasePool := (.node gPool2p44_pool44_part_0437
    gPool2p44_pool44_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0442 : BasePool := (.node gPool2p44_pool44_part_0434
    gPool2p44_pool44_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0443 : BasePool := (.node gPool2p44_pool44_part_0427
    gPool2p44_pool44_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0444 : BasePool := (.node gPool2p44_pool44_part_0412
    gPool2p44_pool44_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0445 : BasePool := (.leaf ⟨((-3647, 1504, -4340), (4496,
    2303,
    -2980), (940, -5180, -2585)), 1, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0446 : BasePool := (.leaf ⟨((5375, -700, 2240), (2212,
    -359,
    -5420),
    (784, 5812, -65)), 1, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0447 : BasePool := (.node gPool2p44_pool44_part_0445
    gPool2p44_pool44_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0448 : BasePool := (.leaf ⟨((3745, 1240, -4340), (-4216,
    2975, -2788),
    (1612, 4900, 2791)), 1, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0449 : BasePool := (.leaf ⟨((-5735, -476, 1132), (-740,
    -2975, -5000), (980,
    -5032, 2849)), 1, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0450 : BasePool := (.node gPool2p44_pool44_part_0448
    gPool2p44_pool44_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0451 : BasePool := (.node gPool2p44_pool44_part_0447
    gPool2p44_pool44_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0452 : BasePool := (.leaf ⟨((4135, 4084, -788), (-2860,
    1985, -4720),
    (-3020, 3712, 3391)), 1, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0453 : BasePool := (.leaf ⟨((-5015, 1360, -2720), (80,
    5303,
    2504), (3040,
    2104, -4553)), 1, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0454 : BasePool := (.node gPool2p44_pool44_part_0452
    gPool2p44_pool44_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0455 : BasePool := (.leaf ⟨((4697, -604, 3460), (-3004,
    2303, 4480),
    (-1820, -5360, 1535)), 2, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0456 : BasePool := (.leaf ⟨((5695, 340, -1360), (-1292,
    3481, -4540), (544,
    4708, 3455)), 2, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0457 : BasePool := (.node gPool2p44_pool44_part_0455
    gPool2p44_pool44_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0458 : BasePool := (.node gPool2p44_pool44_part_0454
    gPool2p44_pool44_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0459 : BasePool := (.node gPool2p44_pool44_part_0451
    gPool2p44_pool44_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0460 : BasePool := (.leaf ⟨((5785, 740, -620), (964,
    -4225,
    3952), (52, -4000, -4289)), 3, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0461 : BasePool := (.leaf ⟨((353, 1720, -5596), (-5800,
    865,
    -100),
    (796, 5540, 1753)), 3, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0462 : BasePool := (.node gPool2p44_pool44_part_0460
    gPool2p44_pool44_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0463 : BasePool := (.leaf ⟨((-1705, -2840, -4840), (4904,
    1705, -2728),
    (2728, -4840, 1879)), 3, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0464 : BasePool := (.leaf ⟨((4505, 3460, 1460), (-2788,
    4609, -2320),
    (-2516, 1088, 5185)), 3, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0465 : BasePool := (.node gPool2p44_pool44_part_0463
    gPool2p44_pool44_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0466 : BasePool := (.node gPool2p44_pool44_part_0462
    gPool2p44_pool44_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0467 : BasePool := (.leaf ⟨((-4225, -3524, -2032), (740,
    2215, -5380), (4000, -4132, -1151)), 3, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0468 : BasePool := (.leaf ⟨((4279, 3272, -2320), (-1480,
    -1865, -5360), (-3728, 4496, -535)), 4, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0469 : BasePool := (.node gPool2p44_pool44_part_0467
    gPool2p44_pool44_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0470 : BasePool := (.leaf ⟨((-4135, -3700, 1900),
    (1900, 703, 5504), (-3700, 4496, 703)), 2, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0471 : BasePool := (.leaf ⟨((-3455, -4672, -796), (1360,
    -1921, 5372), (-4540, 2980, 2215)), 4, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0472 : BasePool := (.node gPool2p44_pool44_part_0470
    gPool2p44_pool44_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0473 : BasePool := (.node gPool2p44_pool44_part_0469
    gPool2p44_pool44_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0474 : BasePool := (.node gPool2p44_pool44_part_0466
    gPool2p44_pool44_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0475 : BasePool := (.node gPool2p44_pool44_part_0459
    gPool2p44_pool44_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0476 : BasePool := (.leaf ⟨((5085, -2910, 270), (978,
    2205,
    5346), (-2754, -4590, 2397)), 0, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0477 : BasePool := (.leaf ⟨((2615,
    -4384, 2888), (-3040, -3895, -3160), (4280, -88, -4009)), 1, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0478 : BasePool := (.node gPool2p44_pool44_part_0476
    gPool2p44_pool44_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0479 : BasePool := (.leaf ⟨((5215,
    -2060, 1720), (-2380, -5287, 884), (1240, -1484, -5537)), 1, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0480 : BasePool := (.leaf ⟨((-5705, -296,
    -1328), (1240, 1225, -5600), (560, -5728, -1129)), 1, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0481 : BasePool := (.node gPool2p44_pool44_part_0479
    gPool2p44_pool44_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0482 : BasePool := (.node gPool2p44_pool44_part_0478
    gPool2p44_pool44_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0483 : BasePool := (.leaf ⟨((865, -100, 5800), (5540,
    1753,
    -796), (-1720, 5596, 353)), 3, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0484 : BasePool := (.leaf ⟨((-1993,
    4576, -3080), (4576, -457, -3640), (-3080, -3640, -3415)), 4, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0485 : BasePool := (.node gPool2p44_pool44_part_0483
    gPool2p44_pool44_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0486 : BasePool := (.leaf ⟨((-115, -2530, 5290), (-506,
    -5267, -2530), (5842, -506, -115)), 2, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0487 : BasePool := (.leaf ⟨((415,
    3640, -4580), (-3304, 3935, 2828), (4828, 2380, 2329)), 1, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0488 : BasePool := (.node gPool2p44_pool44_part_0486
    gPool2p44_pool44_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0489 : BasePool := (.node gPool2p44_pool44_part_0485
    gPool2p44_pool44_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0490 : BasePool := (.node gPool2p44_pool44_part_0482
    gPool2p44_pool44_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0491 : BasePool := (.leaf ⟨((865, 5800, 100), (-1720,
    353,
    -5596), (-5540, 796, 1753)), 1, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0492 : BasePool := (.leaf ⟨((3295, 2104, 4372), (4840,
    -1055, -3140), (-340, 5372, -2329)), 1, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0493 : BasePool := (.node gPool2p44_pool44_part_0491
    gPool2p44_pool44_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0494 : BasePool := (.leaf ⟨((-5287, -2380, 884), (-2516,
    5185, -1088), (-340, -1360, -5695)), 1, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0495 : BasePool := (.leaf ⟨((-2431, -4420, 2992), (-3740,
    -935, -4420), (3808, -3740, -2431)), 2, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0496 : BasePool := (.node gPool2p44_pool44_part_0494
    gPool2p44_pool44_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0497 : BasePool := (.node gPool2p44_pool44_part_0493
    gPool2p44_pool44_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0498 : BasePool := (.leaf ⟨((-5267, 2530, -506), (-506,
    115,
    5842), (2530, 5290, 115)), 1, 2, 14,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0499 : BasePool := (.leaf ⟨((-1869, -5130, -2142), (3690,
    -2835, 3570), (-4158, -210, 4131)), 0, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0500 : BasePool := (.node gPool2p44_pool44_part_0498
    gPool2p44_pool44_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0501 : BasePool := (.leaf ⟨((2205, 2910, -4590), (978,
    -5085, -2754), (-5346, 270, -2397)), 0, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0502 : BasePool := (.leaf ⟨((4995, -2790, 1290), (2538,
    2355, -4734), (1734, 4590, 3213)), 0, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0503 : BasePool := (.node gPool2p44_pool44_part_0501
    gPool2p44_pool44_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0504 : BasePool := (.node gPool2p44_pool44_part_0500
    gPool2p44_pool44_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0505 : BasePool := (.node gPool2p44_pool44_part_0497
    gPool2p44_pool44_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0506 : BasePool := (.node gPool2p44_pool44_part_0490
    gPool2p44_pool44_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0507 : BasePool := (.node gPool2p44_pool44_part_0475
    gPool2p44_pool44_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0508 : BasePool := (.node gPool2p44_pool44_part_0444
    gPool2p44_pool44_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0509 : BasePool := (.node gPool2p44_pool44_part_0381
    gPool2p44_pool44_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p44_pool44_part_0510 : BasePool := (.node gPool2p44_pool44_part_0254
    gPool2p44_pool44_part_0509)

/-- Generated certificate root. -/
noncomputable def pool44 : BasePool := gPool2p44_pool44_part_0510

theorem pool44_ok : poolValid 17 23 dirs17 dirs23 pool44 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
