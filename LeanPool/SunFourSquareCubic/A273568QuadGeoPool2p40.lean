/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p40 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool40` for the quad geo pool2p40 case. -/
noncomputable abbrev gPool2p40_pool40Part0000 : BasePool := (.leaf ⟨((4151, 3200, 2632), (2368,
    1225, -5224), (-3400, 4760, -425)), 2, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0001 : BasePool := (.leaf ⟨((-2585, 1684, 4988), (-3860,
    -4385,
    -520), (3580, -3512, 3041)), 2, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0002 : BasePool := (.node gPool2p40_pool40Part0000
    gPool2p40_pool40Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0003 : BasePool := (.leaf ⟨((1225, -3736, -4352), (-4760,
    -3145, 1360), (-3200, 3248, -3689)), 3, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0004 : BasePool := (.leaf ⟨((-4097, 1904, 3740), (-3904,
    -3647, -2420), (1540, -4180, 3815)), 4, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0005 : BasePool := (.node gPool2p40_pool40Part0003
    gPool2p40_pool40Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0006 : BasePool := (.node gPool2p40_pool40Part0002
    gPool2p40_pool40Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0007 : BasePool := (.leaf ⟨((2497, 1040,
    5204), (-5120, 1985, 2060), (-1396, -5420, 1753)), 4, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0008 : BasePool := (.leaf ⟨((5405, -1610,
    -1610), (-2254, -3197, -4370), (322, 4646, -3565)), 4, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0009 : BasePool := (.node gPool2p40_pool40Part0007
    gPool2p40_pool40Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0010 : BasePool := (.leaf ⟨((4735,
    -2140, -2720), (3196, 935, 4828), (-1328, -5380, 1921)), 3, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0011 : BasePool := (.leaf ⟨((2945, 3040,
    -4060), (-2128, -3521, -4180), (-4604, 3572, -665)), 3, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0012 : BasePool := (.node gPool2p40_pool40Part0010
    gPool2p40_pool40Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0013 : BasePool := (.node gPool2p40_pool40Part0009
    gPool2p40_pool40Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0014 : BasePool := (.node gPool2p40_pool40Part0006
    gPool2p40_pool40Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0015 : BasePool := (.leaf ⟨((1955, 3910, 3910), (-5290,
    115,
    2530), (1610, -4370, 3565)), 4, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0016 : BasePool := (.leaf ⟨((-2465, -4760, -2380),
    (-4760,
    3145, -1360), (2380, 1360, -5185)), 2, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0017 : BasePool := (.node gPool2p40_pool40Part0015
    gPool2p40_pool40Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0018 : BasePool := (.leaf ⟨((1683, 5406, -1530), (-306,
    1683, 5610), (5610, -1530, 765)), 0, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0019 : BasePool := (.leaf ⟨((-2355, -5310, 810), (-2790,
    1965, 4770), (-4590, 1530, -3315)), 0, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0020 : BasePool := (.node gPool2p40_pool40Part0018
    gPool2p40_pool40Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0021 : BasePool := (.node gPool2p40_pool40Part0017
    gPool2p40_pool40Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0022 : BasePool := (.leaf ⟨((2093, 230, 5474), (-1426,
    -5635, 782), (5290, -1610, -1955)), 1, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0023 : BasePool := (.leaf ⟨((2093, 5290, 1426), (5474,
    -1955, -782), (-230, 1610, -5635)), 4, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0024 : BasePool := (.node gPool2p40_pool40Part0022
    gPool2p40_pool40Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0025 : BasePool := (.leaf ⟨((2461, 5290, 598), (1150,
    115,
    -5750), (-5198, 2530, -989)), 1, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0026 : BasePool := (.leaf ⟨((3197, 4646, -1610), (-4370,
    3565, 1610), (2254, 322, 5405)), 2, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0027 : BasePool := (.node gPool2p40_pool40Part0025
    gPool2p40_pool40Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0028 : BasePool := (.node gPool2p40_pool40Part0024
    gPool2p40_pool40Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0029 : BasePool := (.node gPool2p40_pool40Part0021
    gPool2p40_pool40Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0030 : BasePool := (.node gPool2p40_pool40Part0014
    gPool2p40_pool40Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0031 : BasePool := (.leaf ⟨((3197, -1610, 4646), (-2254,
    -5405, -322), (4370, -1610, -3565)), 3, 2,
    8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0032 : BasePool := (.leaf ⟨((-3145, -4624, 1768), (1360,
    1207, 5576), (-4760, 3400, 425)), 2, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0033 : BasePool := (.node gPool2p40_pool40Part0031
    gPool2p40_pool40Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0034 : BasePool := (.leaf ⟨((5085, -270, -2910), (870,
    5715,
    990), (2790, -1290, 4995)), 0, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0035 : BasePool := (.leaf ⟨((5185, -2516, 1088), (-2380,
    -5287, -884), (1360, 340, -5695)), 2, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0036 : BasePool := (.node gPool2p40_pool40Part0034
    gPool2p40_pool40Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0037 : BasePool := (.node gPool2p40_pool40Part0033
    gPool2p40_pool40Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0038 : BasePool := (.leaf ⟨((-5593, -1700, 476), (476,
    -2975, -5032), (1700, -4760, 2975)), 3, 2,
    0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0039 : BasePool := (.leaf ⟨((-5085, 1530, -2490), (-2370,
    765, 5310), (1710, 5610, -45)), 0, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0040 : BasePool := (.node gPool2p40_pool40Part0038
    gPool2p40_pool40Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0041 : BasePool := (.leaf ⟨((-3315, -4590, 1530), (810,
    -2355, -5310), (4770, -2790, 1965)), 0, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0042 : BasePool := (.leaf ⟨((2835, 5070, 810), (5130,
    -2835,
    -210), (210, 810, -5805)), 0, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0043 : BasePool := (.node gPool2p40_pool40Part0041
    gPool2p40_pool40Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0044 : BasePool := (.node gPool2p40_pool40Part0040
    gPool2p40_pool40Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0045 : BasePool := (.node gPool2p40_pool40Part0037
    gPool2p40_pool40Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0046 : BasePool := (.leaf ⟨((3383, 2720, 3944), (544,
    -5015,
    2992), (4760, -1360, -3145)), 1, 2, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0047 : BasePool := (.leaf ⟨((5287, -2516, 340), (2380,
    5185,
    1360), (-884, -1088, 5695)), 1, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0048 : BasePool := (.node gPool2p40_pool40Part0046
    gPool2p40_pool40Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0049 : BasePool := (.leaf ⟨((-5805, -210, 810), (-810,
    2835,
    -5070), (-210, -5130, -2835)), 0, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0050 : BasePool := (.leaf ⟨((-4505, 340, -3740), (-3140,
    -3545, 3460), (-2060, 4660, 2905)), 1, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0051 : BasePool := (.node gPool2p40_pool40Part0049
    gPool2p40_pool40Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0052 : BasePool := (.node gPool2p40_pool40Part0048
    gPool2p40_pool40Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0053 : BasePool := (.leaf ⟨((5735, -1060, 620), (-980,
    -5735, -740), (740, 620, -5785)), 1, 0, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0054 : BasePool := (.leaf ⟨((4865, 3200, -700), (3200,
    -4375, 2240), (700, -2240, -5375)), 1, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0055 : BasePool := (.node gPool2p40_pool40Part0053
    gPool2p40_pool40Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0056 : BasePool := (.leaf ⟨((-5695, -940, 1040), (-340,
    -3295, -4840), (1360, -4760, 3145)), 1, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0057 : BasePool := (.leaf ⟨((-935, -1220, -5660), (-340,
    5735, -1180), (5780, 140, -985)), 1, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0058 : BasePool := (.node gPool2p40_pool40Part0056
    gPool2p40_pool40Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0059 : BasePool := (.node gPool2p40_pool40Part0055
    gPool2p40_pool40Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0060 : BasePool := (.node gPool2p40_pool40Part0052
    gPool2p40_pool40Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0061 : BasePool := (.node gPool2p40_pool40Part0045
    gPool2p40_pool40Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0062 : BasePool := (.node gPool2p40_pool40Part0030
    gPool2p40_pool40Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0063 : BasePool := (.leaf ⟨((-935, -5660, -1220), (5780,
    -985, 140), (-340,
    -1180, 5735)), 1, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0064 : BasePool := (.leaf ⟨((-2615, -5240, -320), (-4280,
    2335, -3260), (3040,
    -1220, -4865)), 1, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0065 : BasePool := (.node gPool2p40_pool40Part0063
    gPool2p40_pool40Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0066 : BasePool := (.leaf ⟨((-2615, -320, -5240), (3040,
    -4865, -1220),
    (-4280, -3260, 2335)), 1, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0067 : BasePool := (.leaf ⟨((4865, 320, 3260), (3040,
    -2615,
    -4280), (1220,
    5240, -2335)), 1, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0068 : BasePool := (.node gPool2p40_pool40Part0066
    gPool2p40_pool40Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0069 : BasePool := (.node gPool2p40_pool40Part0065
    gPool2p40_pool40Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0070 : BasePool := (.leaf ⟨((-415, 4580, 3640), (-5540,
    865,
    -1720), (-1880, -3560, 4265)), 2, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0071 : BasePool := (.leaf ⟨((4865, 2980, -1360), (2140,
    -4735,
    -2720), (-2480, 1760, -5015)), 3, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0072 : BasePool := (.node gPool2p40_pool40Part0070
    gPool2p40_pool40Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0073 : BasePool := (.leaf ⟨((935, 5260, 2420), (-4420,
    -935,
    3740), (3740, -2420, 3815)), 3, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0074 : BasePool := (.leaf ⟨((-3935, -3640, -2380), (280,
    -3415,
    4760), (-4340, 3080, 2465)), 4, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0075 : BasePool := (.node gPool2p40_pool40Part0073
    gPool2p40_pool40Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0076 : BasePool := (.node gPool2p40_pool40Part0072
    gPool2p40_pool40Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0077 : BasePool := (.node gPool2p40_pool40Part0069
    gPool2p40_pool40Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0078 : BasePool := (.leaf ⟨((1535, 3460,
    4480), (5380, -2335, -40), (1760, 4120, -3785)), 4, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0079 : BasePool := (.leaf ⟨((4135, 4100, -700),
    (3700, -3175, 3260), (1900, -2740, -4825)), 4, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0080 : BasePool := (.node gPool2p40_pool40Part0078
    gPool2p40_pool40Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0081 : BasePool := (.leaf ⟨((-2665, 1040,
    -5120), (4720, -1985, -2860), (-2240, -5420, 65)), 2, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0082 : BasePool := (.leaf ⟨((5065, -2560, 1480),
    (-2720, -5185, 340), (1160, -980, -5665)), 3, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0083 : BasePool := (.node gPool2p40_pool40Part0081
    gPool2p40_pool40Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0084 : BasePool := (.node gPool2p40_pool40Part0080
    gPool2p40_pool40Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0085 : BasePool := (.leaf ⟨((4825,
    -2740, 1900), (-3260, -3175, 3700), (-700, -4100, -4135)), 3, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0086 : BasePool := (.leaf ⟨((-3815,
    -1540, 4180), (-4180, -665, -4060), (1540, -5620, -665)), 3, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0087 : BasePool := (.node gPool2p40_pool40Part0085
    gPool2p40_pool40Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0088 : BasePool := (.leaf ⟨((3785, -2240, 3880), (2720,
    5185, 340), (-3560, 1580, 4385)), 4, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0089 : BasePool := (.leaf ⟨((3785,
    3880, -2240), (-3560, 4385, 1580), (2720, 340, 5185)), 4, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0090 : BasePool := (.node gPool2p40_pool40Part0088
    gPool2p40_pool40Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0091 : BasePool := (.node gPool2p40_pool40Part0087
    gPool2p40_pool40Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0092 : BasePool := (.node gPool2p40_pool40Part0084
    gPool2p40_pool40Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0093 : BasePool := (.node gPool2p40_pool40Part0077
    gPool2p40_pool40Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0094 : BasePool := (.leaf ⟨((4995, -1290, 2790), (2922,
    3645, -3546), (-954, 4410, 3747)), 0, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0095 : BasePool := (.leaf ⟨((765, 1530, 5610), (2646,
    4947,
    -1710), (-5178, 2754, -45)), 0, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0096 : BasePool := (.node gPool2p40_pool40Part0094
    gPool2p40_pool40Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0097 : BasePool := (.leaf ⟨((765, -4590, -3570), (-990,
    -3651, 4482), (-5730, 18, -1251)), 0, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0098 : BasePool := (.leaf ⟨((-2835, -4866, -1638), (3570,
    -3213, 3366), (-3690, 630, 4515)), 0, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0099 : BasePool := (.node gPool2p40_pool40Part0097
    gPool2p40_pool40Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0100 : BasePool := (.node gPool2p40_pool40Part0096
    gPool2p40_pool40Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0101 : BasePool := (.leaf ⟨((-2835, -1638, -4866), (3690,
    -4515, -630), (-3570, -3366, 3213)), 0, 6, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0102 : BasePool := (.leaf ⟨((-2975, -4760, 1700), (4760,
    -1975, 2800), (-1700, 2800, 4865)), 2, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0103 : BasePool := (.node gPool2p40_pool40Part0101
    gPool2p40_pool40Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0104 : BasePool := (.leaf ⟨((-3789, 3798, -2370), (3402,
    4461, 1710), (2910, -270, -5085)), 0, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0105 : BasePool := (.leaf ⟨((45, 5310, 2490), (-4734,
    -1437,
    3150), (3462, -2034, 4275)), 0, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0106 : BasePool := (.node gPool2p40_pool40Part0104
    gPool2p40_pool40Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0107 : BasePool := (.node gPool2p40_pool40Part0103
    gPool2p40_pool40Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0108 : BasePool := (.node gPool2p40_pool40Part0100
    gPool2p40_pool40Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0109 : BasePool := (.leaf ⟨((4995, 2910, -990), (2706,
    -3267, 4050), (1458, -3906, -4125)),
    0, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0110 : BasePool := (.leaf ⟨((4029, 3222, 2790), (3978,
    -4221, -870), (1530, 2490, -5085)), 0, 1,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0111 : BasePool := (.node gPool2p40_pool40Part0109
    gPool2p40_pool40Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0112 : BasePool := (.leaf ⟨((4995, -990, 2910), (1458,
    -4125, -3906), (2706, 4050, -3267)), 0,
    2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0113 : BasePool := (.leaf ⟨((4797, -1950, 2754), (-546,
    4275, 3978), (-3330, -3510, 3315)), 0, 3, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0114 : BasePool := (.node gPool2p40_pool40Part0112
    gPool2p40_pool40Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0115 : BasePool := (.node gPool2p40_pool40Part0111
    gPool2p40_pool40Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0116 : BasePool := (.leaf ⟨((-627, -4230, -4014), (5814,
    -765, -102), (-450, -3990, 4275)),
    0, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0117 : BasePool := (.leaf ⟨((-4947, -3150, -54), (-2754,
    4275, 2922), (-1530, 2490, -5085)), 0, 3,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0118 : BasePool := (.node gPool2p40_pool40Part0116
    gPool2p40_pool40Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0119 : BasePool := (.leaf ⟨((-627, -4014, -4230), (-450,
    4275, -3990), (5814, -102, -765)), 0,
    4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0120 : BasePool := (.leaf ⟨((-4125, 306, 4158), (4050,
    1683,
    3894), (-990, 5610, -1395)), 0, 5, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0121 : BasePool := (.node gPool2p40_pool40Part0119
    gPool2p40_pool40Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0122 : BasePool := (.node gPool2p40_pool40Part0118
    gPool2p40_pool40Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0123 : BasePool := (.node gPool2p40_pool40Part0115
    gPool2p40_pool40Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0124 : BasePool := (.node gPool2p40_pool40Part0108
    gPool2p40_pool40Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0125 : BasePool := (.node gPool2p40_pool40Part0093
    gPool2p40_pool40Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0126 : BasePool := (.node gPool2p40_pool40Part0062
    gPool2p40_pool40Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0127 : BasePool := (.leaf ⟨((-5715, 1314, 102), (270,
    723,
    5814), (1290, 5670, -765)), 0, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0128 : BasePool := (.leaf ⟨((4275, 2034, 3462), (3150,
    1437,
    -4734),
    (-2490, 5310, -45)), 0, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0129 : BasePool := (.node gPool2p40_pool40Part0127
    gPool2p40_pool40Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0130 : BasePool := (.leaf ⟨((-45, 3462, 4734), (-2490,
    4275,
    -3150),
    (-5310, -2034, 1437)), 0, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0131 : BasePool := (.leaf ⟨((3785, 3880, 2240), (-3560,
    4385, -1580),
    (-2720, -340, 5185)), 3, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0132 : BasePool := (.node gPool2p40_pool40Part0130
    gPool2p40_pool40Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0133 : BasePool := (.node gPool2p40_pool40Part0129
    gPool2p40_pool40Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0134 : BasePool := (.leaf ⟨((-5661, -1398, 630), (102,
    2061,
    5490), (-1530, 5310, -1965)), 0, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0135 : BasePool := (.leaf ⟨((4221, -870, 3978), (-2490,
    -5085, 1530),
    (3222, -2790, -4029)), 0, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0136 : BasePool := (.node gPool2p40_pool40Part0134
    gPool2p40_pool40Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0137 : BasePool := (.leaf ⟨((3747, 4410, 954), (3546,
    -3645,
    2922),
    (2790, -1290, -4995)), 0, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0138 : BasePool := (.leaf ⟨((-1155, -5490, -1710), (5598,
    -675, -1614),
    (1314, -1950, 5373)), 0, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0139 : BasePool := (.node gPool2p40_pool40Part0137
    gPool2p40_pool40Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0140 : BasePool := (.node gPool2p40_pool40Part0136
    gPool2p40_pool40Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0141 : BasePool := (.node gPool2p40_pool40Part0133
    gPool2p40_pool40Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0142 : BasePool := (.leaf ⟨((2259, 4638, -2790),
    (-3138, -1341, -4770), (-4410, 3330, 1965)), 0, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0143 : BasePool := (.leaf ⟨((4797, -1950, -2754),
    (-546, 4275, -3978), (3330, 3510, 3315)), 0, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0144 : BasePool := (.node gPool2p40_pool40Part0142
    gPool2p40_pool40Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0145 : BasePool := (.leaf ⟨((5085, 2910, -270),
    (-978, 2205, 5346), (2754, -4590, 2397)), 0, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0146 : BasePool := (.leaf ⟨((5283, -1194, -2250), (-870,
    -5715, 990), (-2394, -558, -5325)), 0, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0147 : BasePool := (.node gPool2p40_pool40Part0145
    gPool2p40_pool40Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0148 : BasePool := (.node gPool2p40_pool40Part0144
    gPool2p40_pool40Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0149 : BasePool := (.leaf ⟨((-2835, 3570,
    -3690), (210, -4131, -4158), (-5130, -2142, 1869)), 0, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0150 : BasePool := (.leaf ⟨((4515, 2718,
    -2574), (1710, -5085, -2370), (-3330, 1074, -4707)), 0, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0151 : BasePool := (.node gPool2p40_pool40Part0149
    gPool2p40_pool40Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0152 : BasePool := (.leaf ⟨((2925,
    126, 5082), (3150, 4557, -1926), (-3990, 3690, 2205)), 0, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0153 : BasePool := (.leaf ⟨((2593, 5224,
    -620), (5176, -2657, -740), (-940, -220, -5785)), 1, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0154 : BasePool := (.node gPool2p40_pool40Part0152
    gPool2p40_pool40Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0155 : BasePool := (.node gPool2p40_pool40Part0151
    gPool2p40_pool40Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0156 : BasePool := (.node gPool2p40_pool40Part0148
    gPool2p40_pool40Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0157 : BasePool := (.node gPool2p40_pool40Part0141
    gPool2p40_pool40Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0158 : BasePool := (.leaf ⟨((-4223, 1936, 3580), (4064,
    1727, 3860), (220, 5260, -2585)), 1, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0159 : BasePool := (.leaf ⟨((2975, 1700, 4760), (3932,
    -4249, -940), (3176, 3668, -3295)), 1, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0160 : BasePool := (.node gPool2p40_pool40Part0158
    gPool2p40_pool40Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0161 : BasePool := (.leaf ⟨((-4639, -3580, 248), (-452,
    985,
    5764), (-3560, 4540, -1055)), 1, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0162 : BasePool := (.leaf ⟨((1375,
    5260, 2200), (2356, -2585, 4708), (5192, -220, -2719)), 1, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0163 : BasePool := (.node gPool2p40_pool40Part0161
    gPool2p40_pool40Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0164 : BasePool := (.node gPool2p40_pool40Part0160
    gPool2p40_pool40Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0165 : BasePool := (.leaf ⟨((-4223, 3580, 1936), (-220,
    2585, -5260), (-4064, -3860, -1727)), 1, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0166 : BasePool := (.leaf ⟨((5735, -340, -1180), (-844,
    -5185, -2608), (-892, 2720, -5119)), 1, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0167 : BasePool := (.node gPool2p40_pool40Part0165
    gPool2p40_pool40Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0168 : BasePool := (.leaf ⟨((5735, 140, 1220), (436,
    5215,
    -2648), (-1148, 2680, 5089)), 1, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0169 : BasePool := (.leaf ⟨((2023,
    -1700, 5236), (-5500, -385, 2000), (-236, -5600, -1727)), 1, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0170 : BasePool := (.node gPool2p40_pool40Part0168
    gPool2p40_pool40Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0171 : BasePool := (.node gPool2p40_pool40Part0167
    gPool2p40_pool40Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0172 : BasePool := (.node gPool2p40_pool40Part0164
    gPool2p40_pool40Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0173 : BasePool := (.leaf ⟨((-5567, -1760, 556), (80,
    1535,
    5660), (-1844, 5380, -1433)), 1, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0174 : BasePool := (.leaf ⟨((2303, 5360, -604), (-4480,
    1535, -3460), (-3004, 1820, 4697)), 1, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0175 : BasePool := (.node gPool2p40_pool40Part0173
    gPool2p40_pool40Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0176 : BasePool := (.leaf ⟨((359, -700, -5812), (2212,
    -5375, 784), (-5420, -2240, -65)), 1, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0177 : BasePool := (.leaf ⟨((-1921, -2980, -4672), (5372,
    -2215, -796), (-1360, -4540, 3455)), 1, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0178 : BasePool := (.node gPool2p40_pool40Part0176
    gPool2p40_pool40Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0179 : BasePool := (.node gPool2p40_pool40Part0175
    gPool2p40_pool40Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0180 : BasePool := (.leaf ⟨((-935, -4940, -3020), (5644,
    -95, -1592), (1292, -3160, 4769)), 1, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0181 : BasePool := (.leaf ⟨((4841, -1888, 2720), (-2720,
    -5015, 1360), (1888, -2384, -5015)), 1, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0182 : BasePool := (.node gPool2p40_pool40Part0180
    gPool2p40_pool40Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0183 : BasePool := (.leaf ⟨((-5503, 1904, -700), (-896,
    -4097, -4100), (-1820, -3740, 4135)), 1, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0184 : BasePool := (.leaf ⟨((4063, 4216, 340), (-4184,
    3937,
    1180), (620, -1060, 5735)), 1, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0185 : BasePool := (.node gPool2p40_pool40Part0183
    gPool2p40_pool40Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0186 : BasePool := (.node gPool2p40_pool40Part0182
    gPool2p40_pool40Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0187 : BasePool := (.node gPool2p40_pool40Part0179
    gPool2p40_pool40Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0188 : BasePool := (.node gPool2p40_pool40Part0172
    gPool2p40_pool40Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0189 : BasePool := (.node gPool2p40_pool40Part0157
    gPool2p40_pool40Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0190 : BasePool := (.leaf ⟨((359, -5812, -700), (-5420,
    -65,
    -2240), (2212,
    784, -5375)), 1, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0191 : BasePool := (.leaf ⟨((3175, -1004, 4828), (-2740,
    4415, 2720), (-4100, -3728,
    1921)), 1, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0192 : BasePool := (.node gPool2p40_pool40Part0190
    gPool2p40_pool40Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0193 : BasePool := (.leaf ⟨((-5185, 2516, 1088), (1460,
    4505, -3460), (-2320, -2788,
    -4609)), 1, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0194 : BasePool := (.leaf ⟨((1055, -124, 5768), (-3260,
    4825, 700), (-4760, -3332, 799)),
    1, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0195 : BasePool := (.node gPool2p40_pool40Part0193
    gPool2p40_pool40Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0196 : BasePool := (.node gPool2p40_pool40Part0192
    gPool2p40_pool40Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0197 : BasePool := (.leaf ⟨((415, 5560, -1820), (-3640,
    -1183, -4444), (-4580,
    1444, 3367)), 1, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0198 : BasePool := (.leaf ⟨((-4865, -224, 3268), (-1360,
    -5185, -2380), (2980, -2732,
    4249)), 1, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0199 : BasePool := (.node gPool2p40_pool40Part0197
    gPool2p40_pool40Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0200 : BasePool := (.leaf ⟨((3455, 3812, 2816), (-3260,
    4441, -2012), (-3440, -380,
    4735)), 1, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0201 : BasePool := (.leaf ⟨((-1255, -5596, -1228),
    (-5540,
    865, 1720), (-1460, 1528,
    -5471)), 1, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0202 : BasePool := (.node gPool2p40_pool40Part0200
    gPool2p40_pool40Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0203 : BasePool := (.node gPool2p40_pool40Part0199
    gPool2p40_pool40Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0204 : BasePool := (.node gPool2p40_pool40Part0196
    gPool2p40_pool40Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0205 : BasePool := (.leaf ⟨((-3545, -3068, -3524),
    (-3460,
    -1249,
    4568), (-3140, 4840, -1055)), 1, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0206 : BasePool := (.leaf ⟨((5215, 616, -2612), (-1160,
    5665, -980),
    (2420, 1388, 5159)), 1, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0207 : BasePool := (.node gPool2p40_pool40Part0205
    gPool2p40_pool40Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0208 : BasePool := (.leaf ⟨((-4865, -1700, 2800), (1220,
    -5593,
    -1276), (3040, -476, 4993)), 1, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0209 : BasePool := (.leaf ⟨((3175, 4828, -1004), (4100,
    -1921, 3728),
    (2740, -2720, -4415)), 1, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0210 : BasePool := (.node gPool2p40_pool40Part0208
    gPool2p40_pool40Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0211 : BasePool := (.node gPool2p40_pool40Part0207
    gPool2p40_pool40Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0212 : BasePool := (.leaf ⟨((-5735, -1220, -140), (-740,
    3967, -4256), (980, -4144, -4033)), 1, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0213 : BasePool := (.leaf ⟨((-3545, -3524, -3068),
    (-3140,
    -1055, 4840), (-3460, 4568, -1249)), 1, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0214 : BasePool := (.node gPool2p40_pool40Part0212
    gPool2p40_pool40Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0215 : BasePool := (.leaf ⟨((5185, -2636, -752), (340,
    2215, -5420), (2720, 4748, 2111)), 1, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0216 : BasePool := (.leaf ⟨((-4169, -3992, 1040), (2840,
    -1705,
    4840), (-2992, 3944, 3145)), 2, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0217 : BasePool := (.node gPool2p40_pool40Part0215
    gPool2p40_pool40Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0218 : BasePool := (.node gPool2p40_pool40Part0214
    gPool2p40_pool40Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0219 : BasePool := (.node gPool2p40_pool40Part0211
    gPool2p40_pool40Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0220 : BasePool := (.node gPool2p40_pool40Part0204
    gPool2p40_pool40Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0221 : BasePool := (.leaf ⟨((935,
    5780, 340), (5588, -991, 1480), (1516, 88, -5665)), 2, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0222 : BasePool := (.leaf ⟨((4183, -3656,
    1880), (-2056, -4183, -3560), (3560, 1880, -4265)), 2, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0223 : BasePool := (.node gPool2p40_pool40Part0221
    gPool2p40_pool40Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0224 : BasePool := (.leaf ⟨((2215,
    3820, 3860), (5108, -2881, -80), (1844, 3392, -4415)), 2, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0225 : BasePool := (.leaf ⟨((-3671, -4328,
    -1480), (3560, -3895, 2560), (-2872, 704, 5065)), 2, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0226 : BasePool := (.node gPool2p40_pool40Part0224
    gPool2p40_pool40Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0227 : BasePool := (.node gPool2p40_pool40Part0223
    gPool2p40_pool40Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0228 : BasePool := (.leaf ⟨((5281, 808, 2420), (-2200,
    -1375, 5260), (1292, -5644, -935)), 2, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0229 : BasePool := (.leaf ⟨((-2239, 3248, -4340), (-4480,
    1535, 3460), (3052, 4636, 1895)), 2, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0230 : BasePool := (.node gPool2p40_pool40Part0228
    gPool2p40_pool40Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0231 : BasePool := (.leaf ⟨((457, -2720, -5176), (1760,
    5015, -2480), (5576, -1360, 1207)), 2, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0232 : BasePool := (.leaf ⟨((2023, 5500, 236), (1700,
    -385,
    -5600), (-5236, 2000, -1727)), 2, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0233 : BasePool := (.node gPool2p40_pool40Part0231
    gPool2p40_pool40Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0234 : BasePool := (.node gPool2p40_pool40Part0230
    gPool2p40_pool40Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0235 : BasePool := (.node gPool2p40_pool40Part0227
    gPool2p40_pool40Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0236 : BasePool := (.leaf ⟨((-2401, -5032, -1820), (3400,
    -2975, 3740), (-4132, 476, 4135)), 2, 4,
    2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0237 : BasePool := (.leaf ⟨((-5503, 1904, 700), (-896,
    -4097, 4100), (1820, 3740, 4135)), 2, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0238 : BasePool := (.node gPool2p40_pool40Part0236
    gPool2p40_pool40Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0239 : BasePool := (.leaf ⟨((5081, -1708, 2380), (2380,
    5185, -1360), (-1708, 2144, 5185)), 2, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0240 : BasePool := (.leaf ⟨((-2527, -5164, -1160), (4564,
    -2777, 2420), (-2680, 140, 5215)), 2, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0241 : BasePool := (.node gPool2p40_pool40Part0239
    gPool2p40_pool40Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0242 : BasePool := (.node gPool2p40_pool40Part0238
    gPool2p40_pool40Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0243 : BasePool := (.leaf ⟨((3425, 4700, 760), (3748,
    -3239,
    3140), (2936, -1348, -4895)), 2, 4,
    11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0244 : BasePool := (.leaf ⟨((4097, 1904, -3740), (-896,
    5503, 1820), (4100, -700, 4135)), 2, 4, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0245 : BasePool := (.node gPool2p40_pool40Part0243
    gPool2p40_pool40Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0246 : BasePool := (.leaf ⟨((4063, -4184, 620), (-4216,
    -3937, 1060), (-340, -1180, -5735)), 2, 4,
    17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0247 : BasePool := (.leaf ⟨((5015, 2480, -1760), (-2992,
    4631, -2000), (544, 2608, 5225)), 2, 4, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0248 : BasePool := (.node gPool2p40_pool40Part0246
    gPool2p40_pool40Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0249 : BasePool := (.node gPool2p40_pool40Part0245
    gPool2p40_pool40Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0250 : BasePool := (.node gPool2p40_pool40Part0242
    gPool2p40_pool40Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0251 : BasePool := (.node gPool2p40_pool40Part0235
    gPool2p40_pool40Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0252 : BasePool := (.node gPool2p40_pool40Part0220
    gPool2p40_pool40Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0253 : BasePool := (.node gPool2p40_pool40Part0189
    gPool2p40_pool40Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0254 : BasePool := (.node gPool2p40_pool40Part0126
    gPool2p40_pool40Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0255 : BasePool := (.leaf ⟨((-5735, 1132, 476),
    (980, 2849, 5032), (740, 5000, -2975)), 2, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0256 : BasePool := (.leaf ⟨((5815, 760, 80), (760, -5687,
    -1216), (-80, 1216, -5737)), 2, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0257 : BasePool := (.node gPool2p40_pool40Part0255
    gPool2p40_pool40Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0258 : BasePool := (.leaf ⟨((4825, 3028, -1396), (1900,
    -479,
    5528), (2740, -5000, -1375)), 2, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0259 : BasePool := (.leaf ⟨((4895, -2968, 1276), (2840,
    2849, -4268),
    (1540, 4180, 3815)), 2, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0260 : BasePool := (.node gPool2p40_pool40Part0258
    gPool2p40_pool40Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0261 : BasePool := (.node gPool2p40_pool40Part0257
    gPool2p40_pool40Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0262 : BasePool := (.leaf ⟨((-4865, -1568, 2876), (2480,
    1601, 5068), (-2140, 5420, -665)), 2, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0263 : BasePool := (.leaf ⟨((3935, 1484, -4088), (-4340,
    985,
    -3820), (-280, 5588, 1759)), 2, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0264 : BasePool := (.node gPool2p40_pool40Part0262
    gPool2p40_pool40Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0265 : BasePool := (.leaf ⟨((-5855, 172, 296), (340,
    2329,
    5372), (40, 5380, -2335)), 2, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0266 : BasePool := (.leaf ⟨((-4505, -3644, 908), (3740,
    -4225, 1600),
    (-340, 1808, 5569)), 2, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0267 : BasePool := (.node gPool2p40_pool40Part0265
    gPool2p40_pool40Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0268 : BasePool := (.node gPool2p40_pool40Part0264
    gPool2p40_pool40Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0269 : BasePool := (.node gPool2p40_pool40Part0261
    gPool2p40_pool40Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0270 : BasePool := (.leaf ⟨((-2975, -4964, -952),
    (3740, -2905, 3460), (-3400, 1148, 4639)), 2, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0271 : BasePool := (.leaf ⟨((-5065, 2720, -1160),
    (-2720, -3383, 3944), (1160, 3944, 4183)), 2, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0272 : BasePool := (.node gPool2p40_pool40Part0270
    gPool2p40_pool40Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0273 : BasePool := (.leaf ⟨((-2615, -5240, 320),
    (-5000, 2377, -1936), (1600, -1136, -5527)), 2, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0274 : BasePool := (.leaf ⟨((-4375, -3712, 1216),
    (3200, -2359, 4312), (-2240, 3880, 3785)), 2, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0275 : BasePool := (.node gPool2p40_pool40Part0273
    gPool2p40_pool40Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0276 : BasePool := (.node gPool2p40_pool40Part0272
    gPool2p40_pool40Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0277 : BasePool := (.leaf ⟨((385, 5500,
    2000), (-4900, -793, 3124), (3200, -1876, 4543)), 2, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0278 : BasePool := (.leaf ⟨((-5441, -1900,
    -1088), (-2188, 4825, 2516), (80, 2740, -5185)), 3, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0279 : BasePool := (.node gPool2p40_pool40Part0277
    gPool2p40_pool40Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0280 : BasePool := (.leaf ⟨((-4169, 1040,
    -3992), (2992, -3145, -3944), (-2840, -4840, 1705)), 3, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0281 : BasePool := (.leaf ⟨((4183, 1880,
    -3656), (-3560, 4265, -1880), (2056, 3560, 4183)), 3, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0282 : BasePool := (.node gPool2p40_pool40Part0280
    gPool2p40_pool40Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0283 : BasePool := (.node gPool2p40_pool40Part0279
    gPool2p40_pool40Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0284 : BasePool := (.node gPool2p40_pool40Part0276
    gPool2p40_pool40Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0285 : BasePool := (.node gPool2p40_pool40Part0269
    gPool2p40_pool40Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0286 : BasePool := (.leaf ⟨((5665, 1160, -980), (-616,
    5215,
    2612), (1388, -2420, 5159)), 3, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0287 : BasePool := (.leaf ⟨((5185, -1360, 2380), (-224,
    4865, 3268), (-2732, -2980, 4249)), 3, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0288 : BasePool := (.node gPool2p40_pool40Part0286
    gPool2p40_pool40Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0289 : BasePool := (.leaf ⟨((-3671, -1480, -4328), (2872,
    -5065, -704), (-3560, -2560, 3895)), 3, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0290 : BasePool := (.leaf ⟨((-4385, 3560, -1580), (2056,
    95,
    -5492), (-3308, -4660, -1319)), 3, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0291 : BasePool := (.node gPool2p40_pool40Part0289
    gPool2p40_pool40Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0292 : BasePool := (.node gPool2p40_pool40Part0288
    gPool2p40_pool40Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0293 : BasePool := (.leaf ⟨((2215, 3860, 3820), (1844,
    -4415, 3392), (5108, -80, -2881)), 3, 2, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0294 : BasePool := (.leaf ⟨((-2401, -1820, -5032),
    (-4132,
    4135, 476), (3400, 3740, -2975)), 3, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0295 : BasePool := (.node gPool2p40_pool40Part0293
    gPool2p40_pool40Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0296 : BasePool := (.leaf ⟨((-5503, 700, 1904), (-1820,
    -4135, -3740), (896, -4100, 4097)), 3, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0297 : BasePool := (.leaf ⟨((5735, -140, 1220), (-436,
    5215,
    2648), (-1148, -2680, 5089)), 3, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0298 : BasePool := (.node gPool2p40_pool40Part0296
    gPool2p40_pool40Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0299 : BasePool := (.node gPool2p40_pool40Part0295
    gPool2p40_pool40Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0300 : BasePool := (.node gPool2p40_pool40Part0292
    gPool2p40_pool40Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0301 : BasePool := (.leaf ⟨((-1993, -3080, -4576),
    (-3080,
    -3415, 3640), (-4576, 3640, -457)), 3,
    3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0302 : BasePool := (.leaf ⟨((3425, 760, 4700), (2936,
    -4895,
    -1348), (3748, 3140, -3239)), 3, 3, 9,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0303 : BasePool := (.node gPool2p40_pool40Part0301
    gPool2p40_pool40Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0304 : BasePool := (.leaf ⟨((4097, -3740, 1904), (4100,
    4135, -700), (-896, 1820, 5503)), 3, 3, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0305 : BasePool := (.leaf ⟨((5015, -1760, 2480), (544,
    5225,
    2608), (-2992, -2000, 4631)), 3, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0306 : BasePool := (.node gPool2p40_pool40Part0304
    gPool2p40_pool40Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0307 : BasePool := (.node gPool2p40_pool40Part0303
    gPool2p40_pool40Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0308 : BasePool := (.leaf ⟨((-4777, 1720, 2936), (3400,
    2615, 4000), (-136, 4960, -3127)), 3, 3,
    18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0309 : BasePool := (.leaf ⟨((4063, 620, -4184), (-340,
    -5735, -1180), (-4216, 1060, -3937)), 3, 3, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0310 : BasePool := (.node gPool2p40_pool40Part0308
    gPool2p40_pool40Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0311 : BasePool := (.leaf ⟨((-5119, 892, 2720), (1180,
    5735,
    340), (-2608, 844, -5185)), 3, 4, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0312 : BasePool := (.leaf ⟨((-1249, -3068, -4840),
    (-3460,
    -3545, 3140), (-4568, 3524, -1055)), 3, 4, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0313 : BasePool := (.node gPool2p40_pool40Part0311
    gPool2p40_pool40Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0314 : BasePool := (.node gPool2p40_pool40Part0310
    gPool2p40_pool40Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0315 : BasePool := (.node gPool2p40_pool40Part0307
    gPool2p40_pool40Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0316 : BasePool := (.node gPool2p40_pool40Part0300
    gPool2p40_pool40Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0317 : BasePool := (.node gPool2p40_pool40Part0285
    gPool2p40_pool40Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0318 : BasePool := (.leaf ⟨((2023, 236, 5500), (5236,
    1727,
    -2000),
    (-1700, 5600, 385)), 3, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0319 : BasePool := (.leaf ⟨((3895, 4184, 1312), (3160,
    -3895, 3040), (3040,
    -1312, -4841)), 3, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0320 : BasePool := (.node gPool2p40_pool40Part0318
    gPool2p40_pool40Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0321 : BasePool := (.leaf ⟨((-4865, -700, -3200), (-2140,
    5017, 2156),
    (2480, 2956, -4417)), 3, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0322 : BasePool := (.leaf ⟨((-2615, 320, -5240), (1600,
    -5527, -1136),
    (-5000, -1936, 2377)), 3, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0323 : BasePool := (.node gPool2p40_pool40Part0321
    gPool2p40_pool40Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0324 : BasePool := (.node gPool2p40_pool40Part0320
    gPool2p40_pool40Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0325 : BasePool := (.leaf ⟨((-865, -4700, -3400), (-4700,
    -1447, 3196), (-3400, 3196, -3553)), 3, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0326 : BasePool := (.leaf ⟨((-5855, 296, 172), (40,
    -2335,
    5380), (340, 5372, 2329)), 3, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0327 : BasePool := (.node gPool2p40_pool40Part0325
    gPool2p40_pool40Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0328 : BasePool := (.leaf ⟨((-4865, 2876, -1568), (-2140,
    -665,
    5420), (2480, 5068, 1601)), 3, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0329 : BasePool := (.leaf ⟨((-1207, -5576, 1360), (-5176,
    457, -2720),
    (2480, -1760, -5015)), 4, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0330 : BasePool := (.node gPool2p40_pool40Part0328
    gPool2p40_pool40Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0331 : BasePool := (.node gPool2p40_pool40Part0327
    gPool2p40_pool40Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0332 : BasePool := (.node gPool2p40_pool40Part0324
    gPool2p40_pool40Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0333 : BasePool := (.leaf ⟨((4895, 760, -3140), (472,
    5471, 2060), (3196, -1972, 4505)), 4, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0334 : BasePool := (.leaf ⟨((-745, 3040, 4960), (-5408,
    1481,
    -1720), (-2144, -4792, 2615)), 4, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0335 : BasePool := (.node gPool2p40_pool40Part0333
    gPool2p40_pool40Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0336 : BasePool := (.leaf ⟨((-5695, 940, -1040), (1292,
    1831, -5420), (-544, -5492, -1985)), 4, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0337 : BasePool := (.leaf ⟨((-1207, 1360, -5576), (2480,
    -5015, -1760), (-5176, -2720, 457)), 4, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0338 : BasePool := (.node gPool2p40_pool40Part0336
    gPool2p40_pool40Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0339 : BasePool := (.node gPool2p40_pool40Part0335
    gPool2p40_pool40Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0340 : BasePool := (.leaf ⟨((4895, -3140,
    760), (3196, 4505, -1972), (472, 2060, 5471)), 4, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0341 : BasePool := (.leaf ⟨((-1025, 1760, -5500),
    (-3344, -4735, -892), (-4708, 2980, 1831)), 4, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0342 : BasePool := (.node gPool2p40_pool40Part0340
    gPool2p40_pool40Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0343 : BasePool := (.leaf ⟨((-745, 4960, 3040),
    (-2144, 2615, -4792), (-5408, -1720, 1481)), 4, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0344 : BasePool := (.leaf ⟨((-4993, 2800, 1276),
    (3040, 4865, 1220), (-476, 1700, -5593)), 4, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0345 : BasePool := (.node gPool2p40_pool40Part0343
    gPool2p40_pool40Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0346 : BasePool := (.node gPool2p40_pool40Part0342
    gPool2p40_pool40Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0347 : BasePool := (.node gPool2p40_pool40Part0339
    gPool2p40_pool40Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0348 : BasePool := (.node gPool2p40_pool40Part0332
    gPool2p40_pool40Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0349 : BasePool := (.leaf ⟨((-3145, -3440, -3560), (4624,
    -535, -3568), (1768, -4720, 2999)), 4, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0350 : BasePool := (.leaf ⟨((-1601, -340, -5632), (-3532,
    -4505, 1276), (-4400, 3740, 1025)), 4, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0351 : BasePool := (.node gPool2p40_pool40Part0349
    gPool2p40_pool40Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0352 : BasePool := (.leaf ⟨((4639, -3400, 1148), (-952,
    -2975, -4964), (3460, 3740, -2905)), 4, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0353 : BasePool := (.leaf ⟨((1831, 5420, 1292), (-5492,
    1985, -544), (-940, -1040, 5695)), 4, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0354 : BasePool := (.node gPool2p40_pool40Part0352
    gPool2p40_pool40Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0355 : BasePool := (.node gPool2p40_pool40Part0351
    gPool2p40_pool40Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0356 : BasePool := (.leaf ⟨((4415, 3040, 2380), (-3824,
    2945, 3332), (532, -4060, 4199)), 4, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0357 : BasePool := (.leaf ⟨((5159, 100, 2788), (2212,
    3425,
    -4216), (-1700, 4760, 2975)), 4, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0358 : BasePool := (.node gPool2p40_pool40Part0356
    gPool2p40_pool40Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0359 : BasePool := (.leaf ⟨((4777, -3400, -136), (-1720,
    -2615, 4960), (-2936, -4000, -3127)), 4, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0360 : BasePool := (.leaf ⟨((-3383, 1760, -4456), (2720,
    -3785, -3560), (-3944, -4120, 1367)), 4, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0361 : BasePool := (.node gPool2p40_pool40Part0359
    gPool2p40_pool40Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0362 : BasePool := (.node gPool2p40_pool40Part0358
    gPool2p40_pool40Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0363 : BasePool := (.node gPool2p40_pool40Part0355
    gPool2p40_pool40Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0364 : BasePool := (.leaf ⟨((-1601, -5632, -340), (4400,
    -1025, -3740), (3532, -1276, 4505)), 4, 4,
    1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0365 : BasePool := (.leaf ⟨((5159, 2788, 100), (1700,
    -2975,
    -4760), (-2212, 4216, -3425)), 4, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0366 : BasePool := (.node gPool2p40_pool40Part0364
    gPool2p40_pool40Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0367 : BasePool := (.leaf ⟨((-2377, 136, -5360), (-3064,
    4777, 1480), (4400, 3400, -1865)), 4, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0368 : BasePool := (.leaf ⟨((5185, -2380, -1360), (1708,
    5081, -2380), (2144, 1708, 5185)), 4, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0369 : BasePool := (.node gPool2p40_pool40Part0367
    gPool2p40_pool40Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0370 : BasePool := (.node gPool2p40_pool40Part0366
    gPool2p40_pool40Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0371 : BasePool := (.leaf ⟨((4777, -136, -3400), (2936,
    3127, 4000), (1720, -4960, 2615)), 4, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0372 : BasePool := (.leaf ⟨((-3383, -4456, 1760), (3944,
    -1367, 4120), (-2720, 3560, 3785)), 4, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0373 : BasePool := (.node gPool2p40_pool40Part0371
    gPool2p40_pool40Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0374 : BasePool := (.leaf ⟨((4505, 3460, -1460), (-2788,
    4609, 2320), (2516, -1088, 5185)), 4, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0375 : BasePool := (.leaf ⟨((-2615, -4000, -3400),
    (-4960,
    3127, 136), (1720, 2936, -4777)), 4, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0376 : BasePool := (.node gPool2p40_pool40Part0374
    gPool2p40_pool40Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0377 : BasePool := (.node gPool2p40_pool40Part0373
    gPool2p40_pool40Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0378 : BasePool := (.node gPool2p40_pool40Part0370
    gPool2p40_pool40Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0379 : BasePool := (.node gPool2p40_pool40Part0363
    gPool2p40_pool40Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0380 : BasePool := (.node gPool2p40_pool40Part0348
    gPool2p40_pool40Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0381 : BasePool := (.node gPool2p40_pool40Part0317
    gPool2p40_pool40Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0382 : BasePool := (.leaf ⟨((3415, -280, 4760), (280,
    -5833,
    -544),
    (4760, 544, -3383)), 4, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0383 : BasePool := (.leaf ⟨((4895, 1348, -2936), (-3140,
    3239, -3748), (760,
    4700, 3425)), 4, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0384 : BasePool := (.node gPool2p40_pool40Part0382
    gPool2p40_pool40Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0385 : BasePool := (.leaf ⟨((-5785, -740, -620), (-220,
    -2657, 5224), (-940,
    5176, 2593)), 4, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0386 : BasePool := (.leaf ⟨((935, 3196, 4828), (5660,
    -1535,
    -80), (1220, 4672,
    -3329)), 4, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0387 : BasePool := (.node gPool2p40_pool40Part0385
    gPool2p40_pool40Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0388 : BasePool := (.node gPool2p40_pool40Part0384
    gPool2p40_pool40Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0389 : BasePool := (.leaf ⟨((5695, -268, 1376), (-340,
    -5849, 268), (1360,
    -340, -5695)), 4, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0390 : BasePool := (.leaf ⟨((3425, 4216, 2212), (-4760,
    2975, 1700), (100, -2788,
    5159)), 4, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0391 : BasePool := (.node gPool2p40_pool40Part0389
    gPool2p40_pool40Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0392 : BasePool := (.leaf ⟨((3415, 4760, -280), (-4760,
    3383, -544), (-280, 544,
    5833)), 4, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0393 : BasePool := (.leaf ⟨((4895, 3196, 472), (-3140,
    4505,
    2060), (760, -1972, 5471)), 4,
    6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0394 : BasePool := (.node gPool2p40_pool40Part0392
    gPool2p40_pool40Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0395 : BasePool := (.node gPool2p40_pool40Part0391
    gPool2p40_pool40Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0396 : BasePool := (.node gPool2p40_pool40Part0388
    gPool2p40_pool40Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0397 : BasePool := (.leaf ⟨((4895, -2936, 1348), (-760,
    -3425, -4700), (3140,
    3748, -3239)), 4, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0398 : BasePool := (.leaf ⟨((935, 4828, 3196), (1220,
    -3329,
    4672), (5660, -80,
    -1535)), 4, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0399 : BasePool := (.node gPool2p40_pool40Part0397
    gPool2p40_pool40Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0400 : BasePool := (.leaf ⟨((5735, 892, 844), (-1180,
    5119,
    2608), (-340, -2720,
    5185)), 4, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0401 : BasePool := (.leaf ⟨((5695, 1376, -268), (1360,
    -5695, -340), (-340, 268, -5849)),
    4, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0402 : BasePool := (.node gPool2p40_pool40Part0400
    gPool2p40_pool40Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0403 : BasePool := (.node gPool2p40_pool40Part0399
    gPool2p40_pool40Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0404 : BasePool := (.leaf ⟨((1955, 3910, 3910), (-5474,
    1955, 782), (-782, -3910,
    4301)), 4, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0405 : BasePool := (.leaf ⟨((1955, -5290, -1610), (-3910,
    -115, -4370), (3910, 2530,
    -3565)), 2, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0406 : BasePool := (.node gPool2p40_pool40Part0404
    gPool2p40_pool40Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0407 : BasePool := (.leaf ⟨((3105, -276, 4968), (4140,
    -3105, -2760), (2760, 4968,
    -1449)), 0, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0408 : BasePool := (.leaf ⟨((-345, -828, -5796), (-4140,
    -4071, 828), (-4140, 4140, -345)),
    0, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0409 : BasePool := (.node gPool2p40_pool40Part0407
    gPool2p40_pool40Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0410 : BasePool := (.node gPool2p40_pool40Part0406
    gPool2p40_pool40Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0411 : BasePool := (.node gPool2p40_pool40Part0403
    gPool2p40_pool40Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0412 : BasePool := (.node gPool2p40_pool40Part0396
    gPool2p40_pool40Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0413 : BasePool := (.leaf ⟨((-2465, 4760, 2380), (4760,
    3145,
    -1360), (-2380, 1360, -5185)), 3, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0414 : BasePool := (.leaf ⟨((-345, 828, 5796), (4140,
    -4071,
    828),
    (4140, 4140, -345)), 0, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0415 : BasePool := (.node gPool2p40_pool40Part0413
    gPool2p40_pool40Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0416 : BasePool := (.leaf ⟨((5695, -340, -1360), (-340,
    5185, -2720),
    (1360, 2720, 5015)), 4, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0417 : BasePool := (.leaf ⟨((4063, 4216, -340), (3400,
    -2975, 3740), (2516,
    -2788, -4505)), 2, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0418 : BasePool := (.node gPool2p40_pool40Part0416
    gPool2p40_pool40Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0419 : BasePool := (.node gPool2p40_pool40Part0415
    gPool2p40_pool40Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0420 : BasePool := (.leaf ⟨((4063, -340, 4216), (2516,
    -4505,
    -2788), (3400, 3740, -2975)), 3, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0421 : BasePool := (.leaf ⟨((-2925, -3990, -3150),
    (-3150,
    4275,
    -2490), (3990, 450, -4275)), 0, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0422 : BasePool := (.node gPool2p40_pool40Part0420
    gPool2p40_pool40Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0423 : BasePool := (.leaf ⟨((-833, 544, 5780), (-1360,
    -5695,
    340), (5644, -1292, 935)), 2, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0424 : BasePool := (.leaf ⟨((-2431, 4420, -2992), (3740,
    -935, -4420),
    (-3808, -3740, -2431)), 3, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0425 : BasePool := (.node gPool2p40_pool40Part0423
    gPool2p40_pool40Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0426 : BasePool := (.node gPool2p40_pool40Part0422
    gPool2p40_pool40Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0427 : BasePool := (.node gPool2p40_pool40Part0419
    gPool2p40_pool40Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0428 : BasePool := (.leaf ⟨((-289, 952, 5780),
    (-5848, 289, -340), (-340, -5780, 935)), 3, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0429 : BasePool := (.leaf ⟨((-2925, 3990, 3150), (3150,
    4275, -2490), (-3990, 450, -4275)), 0, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0430 : BasePool := (.node gPool2p40_pool40Part0428
    gPool2p40_pool40Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0431 : BasePool := (.leaf ⟨((-2665, -5120, -1040),
    (-2240, 65, 5420), (-4720, 2860, -1985)), 4, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0432 : BasePool := (.leaf ⟨((3315, 4590, -1530), (-4770,
    3411, -102), (810, 1302, 5661)), 0, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0433 : BasePool := (.node gPool2p40_pool40Part0431
    gPool2p40_pool40Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0434 : BasePool := (.node gPool2p40_pool40Part0430
    gPool2p40_pool40Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0435 : BasePool := (.leaf ⟨((1705, 4840, -2840),
    (-5560, 1055, -1540), (-760, 3140, 4895)), 1, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0436 : BasePool := (.leaf ⟨((243, -630, 5826), (-5526,
    -1965, 18), (1950, -5490, -675)), 0, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0437 : BasePool := (.node gPool2p40_pool40Part0435
    gPool2p40_pool40Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0438 : BasePool := (.leaf ⟨((-5661, -102, 1530), (-1302,
    3411, -4590), (-810, -4770, -3315)), 0, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0439 : BasePool := (.leaf ⟨((-2593, -940, -5176), (-620,
    5785,
    -740), (5224, 220, -2657)), 1, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0440 : BasePool := (.node gPool2p40_pool40Part0438
    gPool2p40_pool40Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0441 : BasePool := (.node gPool2p40_pool40Part0437
    gPool2p40_pool40Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0442 : BasePool := (.node gPool2p40_pool40Part0434
    gPool2p40_pool40Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0443 : BasePool := (.node gPool2p40_pool40Part0427
    gPool2p40_pool40Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0444 : BasePool := (.node gPool2p40_pool40Part0412
    gPool2p40_pool40Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0445 : BasePool := (.leaf ⟨((2431, 1600, 5092), (2992,
    4225,
    -2756), (-4420, 3740, 935)), 1, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0446 : BasePool := (.leaf ⟨((5375,
    -700, 2240), (1372, 5479, -1580), (-1904, 1972, 5185)), 1, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0447 : BasePool := (.node gPool2p40_pool40Part0445
    gPool2p40_pool40Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0448 : BasePool := (.leaf ⟨((2215,
    -5108, -1844), (3820, 2881, -3392), (3860, 80, 4415)), 1, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0449 : BasePool := (.leaf ⟨((1025, -5632,
    -1276), (-4400, -1601, 3532), (-3740, 340, -4505)), 1, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0450 : BasePool := (.node gPool2p40_pool40Part0448
    gPool2p40_pool40Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0451 : BasePool := (.node gPool2p40_pool40Part0447
    gPool2p40_pool40Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0452 : BasePool := (.leaf ⟨((5015, 1760, 2480), (-2720,
    457,
    5176), (1360, -5576, 1207)), 1, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0453 : BasePool := (.leaf ⟨((-2975, 3556, 3592), (3740,
    -1255, 4340), (3400, 4492, -1631)), 1, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0454 : BasePool := (.node gPool2p40_pool40Part0452
    gPool2p40_pool40Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0455 : BasePool := (.leaf ⟨((-2137, 4340, 3316), (2380,
    -2465, 4760), (4916, 3080, -863)), 2, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0456 : BasePool := (.leaf ⟨((-2849, 1132, 5000), (980,
    5735,
    -740), (-5032, 476, -2975)), 2, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0457 : BasePool := (.node gPool2p40_pool40Part0455
    gPool2p40_pool40Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0458 : BasePool := (.node gPool2p40_pool40Part0454
    gPool2p40_pool40Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0459 : BasePool := (.node gPool2p40_pool40Part0451
    gPool2p40_pool40Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0460 : BasePool := (.leaf ⟨((665, 908, -5756), (-5620,
    1631,
    -392), (1540, 5560, 1055)), 2, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0461 : BasePool := (.leaf ⟨((2975, 3176, -3932), (-4760,
    3295, -940), (1700, 3668, 4249)), 2, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0462 : BasePool := (.node gPool2p40_pool40Part0460
    gPool2p40_pool40Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0463 : BasePool := (.leaf ⟨((-2849, 5000, 1132), (-5032,
    -2975, 476), (980, -740, 5735)), 3, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0464 : BasePool := (.leaf ⟨((-3239, 2252, -4340), (3820,
    4415, -560), (3052, -3136, -3905)), 3, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0465 : BasePool := (.node gPool2p40_pool40Part0463
    gPool2p40_pool40Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0466 : BasePool := (.node gPool2p40_pool40Part0462
    gPool2p40_pool40Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0467 : BasePool := (.leaf ⟨((-2137, 3316, 4340), (-4916,
    863, -3080), (-2380, -4760, 2465)), 3, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0468 : BasePool := (.leaf ⟨((665, -5756, 908), (1540,
    1055,
    5560), (-5620, -392, 1631)), 3, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0469 : BasePool := (.node gPool2p40_pool40Part0467
    gPool2p40_pool40Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0470 : BasePool := (.leaf ⟨((2975, -3932, 3176), (1700,
    4249, 3668), (-4760, -940, 3295)), 3, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0471 : BasePool := (.leaf ⟨((-3785, 3560, 2720), (4120,
    1367, 3944), (1760, 4456, -3383)), 4, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0472 : BasePool := (.node gPool2p40_pool40Part0470
    gPool2p40_pool40Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0473 : BasePool := (.node gPool2p40_pool40Part0469
    gPool2p40_pool40Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0474 : BasePool := (.node gPool2p40_pool40Part0466
    gPool2p40_pool40Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0475 : BasePool := (.node gPool2p40_pool40Part0459
    gPool2p40_pool40Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0476 : BasePool := (.leaf ⟨((3105, 276, -4968), (-4140,
    -3105, -2760), (-2760, 4968,
    -1449)), 0, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0477 : BasePool := (.leaf ⟨((-2975, -3556, -3592),
    (-3740,
    -1255, 4340), (-3400, 4492,
    -1631)), 4, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0478 : BasePool := (.node gPool2p40_pool40Part0476
    gPool2p40_pool40Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0479 : BasePool := (.leaf ⟨((-5865, 0, 0), (0, 3519,
    -4692),
    (0, -4692, -3519)),
    0, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0480 : BasePool := (.leaf ⟨((-3105, -2760, 4140), (4968,
    -1449, 2760), (-276, 4968, 3105)), 0, 4,
    13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0481 : BasePool := (.node gPool2p40_pool40Part0479
    gPool2p40_pool40Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0482 : BasePool := (.node gPool2p40_pool40Part0478
    gPool2p40_pool40Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0483 : BasePool := (.leaf ⟨((-4063, -3400, -2516),
    (-4216,
    2975, 2788), (-340, 3740,
    -4505)), 2, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0484 : BasePool := (.leaf ⟨((-1705, 5560, -760), (4840,
    1055, -3140), (-2840, -1540,
    -4895)), 3, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0485 : BasePool := (.node gPool2p40_pool40Part0483
    gPool2p40_pool40Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0486 : BasePool := (.leaf ⟨((-4947, -1530, -2754), (1530,
    3315, -4590), (2754,
    -4590, -2397)), 0, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0487 : BasePool := (.leaf ⟨((1955, -5290, 1610), (5474,
    2093, 230), (-782, 1426,
    5635)), 1, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0488 : BasePool := (.node gPool2p40_pool40Part0486
    gPool2p40_pool40Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0489 : BasePool := (.node gPool2p40_pool40Part0485
    gPool2p40_pool40Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0490 : BasePool := (.node gPool2p40_pool40Part0482
    gPool2p40_pool40Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0491 : BasePool := (.leaf ⟨((4029, -3978, -1530), (1530,
    3315,
    -4590), (3978, 2754, 3315)), 0, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0492 : BasePool := (.leaf ⟨((-4947, 1530, 2754), (-1530,
    3315, -4590),
    (-2754, -4590, -2397)), 0, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0493 : BasePool := (.node gPool2p40_pool40Part0491
    gPool2p40_pool40Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0494 : BasePool := (.leaf ⟨((3565, -4370, 1610), (4646,
    3197,
    -1610), (322, 2254, 5405)), 2, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0495 : BasePool := (.leaf ⟨((-2431, -3808, 3740), (-2992,
    -2431,
    -4420), (4420, -3740, -935)), 1, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0496 : BasePool := (.node gPool2p40_pool40Part0494
    gPool2p40_pool40Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0497 : BasePool := (.node gPool2p40_pool40Part0493
    gPool2p40_pool40Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0498 : BasePool := (.leaf ⟨((-5215, 140, -2680),
    (2380, -2465, -4760), (-1240, -5320, 2135)), 1, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0499 : BasePool := (.leaf ⟨((4029, -522, -4230),
    (3978, -1629, 3990), (-1530, -5610, -765)), 0, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0500 : BasePool := (.node gPool2p40_pool40Part0498
    gPool2p40_pool40Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0501 : BasePool := (.leaf ⟨((4385, -3880,
    340), (-3560, -3785, 2720), (-1580, -2240, -5185)), 2, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0502 : BasePool := (.leaf ⟨((4135, 4100, 700),
    (3700, -3175, -3260), (-1900, 2740, -4825)), 3, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0503 : BasePool := (.node gPool2p40_pool40Part0501
    gPool2p40_pool40Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0504 : BasePool := (.node gPool2p40_pool40Part0500
    gPool2p40_pool40Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0505 : BasePool := (.node gPool2p40_pool40Part0497
    gPool2p40_pool40Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0506 : BasePool := (.node gPool2p40_pool40Part0490
    gPool2p40_pool40Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0507 : BasePool := (.node gPool2p40_pool40Part0475
    gPool2p40_pool40Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0508 : BasePool := (.node gPool2p40_pool40Part0444
    gPool2p40_pool40Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0509 : BasePool := (.node gPool2p40_pool40Part0381
    gPool2p40_pool40Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p40_pool40Part0510 : BasePool := (.node gPool2p40_pool40Part0254
    gPool2p40_pool40Part0509)

/-- Generated certificate root. -/
noncomputable def pool40 : BasePool := gPool2p40_pool40Part0510

theorem pool40_ok : poolValid 17 23 dirs17 dirs23 pool40 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
