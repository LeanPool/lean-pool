/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p45 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool45` for the quad geo pool2p45 case. -/
noncomputable abbrev gPool2p45_pool45Part0000 : BasePool := (.leaf ⟨((1485, 3570, 4410), (3570,
    -4131, 2142), (4410, 2142, -3219)), 0, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0001 : BasePool := (.leaf ⟨((935, -4828, 3196), (5380,
    1921,
    1328), (-2140, 2720, 4735)), 2, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0002 : BasePool := (.node gPool2p45_pool45Part0000
    gPool2p45_pool45Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0003 : BasePool := (.leaf ⟨((3391, -4720, -788), (-3712,
    -1985,
    -4084), (3020, 2860, -4135)), 3, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0004 : BasePool := (.leaf ⟨((935, 4828, -3196), (-5380,
    1921, 1328),
    (2140, 2720, 4735)), 3, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0005 : BasePool := (.node gPool2p45_pool45Part0003
    gPool2p45_pool45Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0006 : BasePool := (.node gPool2p45_pool45Part0002
    gPool2p45_pool45Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0007 : BasePool := (.leaf ⟨((2215, 3524, 4132), (740,
    4225,
    -4000), (-5380, 2032, 1151)), 3, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0008 : BasePool := (.leaf ⟨((-2777, 140, -5164), (-2420,
    -5215,
    1160), (-4564, 2680, 2527)), 4, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0009 : BasePool := (.node gPool2p45_pool45Part0007
    gPool2p45_pool45Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0010 : BasePool := (.leaf ⟨((-289, -952, 5780), (5848,
    289,
    340), (-340, 5780, 935)), 1, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0011 : BasePool := (.leaf ⟨((-1955, -782, 5474), (-1610,
    5635, 230),
    (-5290, -1426, -2093)), 2, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0012 : BasePool := (.node gPool2p45_pool45Part0010
    gPool2p45_pool45Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0013 : BasePool := (.node gPool2p45_pool45Part0009
    gPool2p45_pool45Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0014 : BasePool := (.node gPool2p45_pool45Part0006
    gPool2p45_pool45Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0015 : BasePool := (.leaf ⟨((-1825, 2900, 4760),
    (1900, -4385, 3400), (5240, 2600, 425)), 1, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0016 : BasePool := (.leaf ⟨((-1225, -1240, 5600), (-4760,
    -2975, -1700), (3200, -4900, -385)), 1, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0017 : BasePool := (.node gPool2p45_pool45Part0015
    gPool2p45_pool45Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0018 : BasePool := (.leaf ⟨((4375, -2240, 3200),
    (-2240, -5375, -700), (3200, -700, -4865)), 2, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0019 : BasePool := (.leaf ⟨((1155, 3690, 4410), (-3366,
    -3213, 3570), (4662, -3234, 1485)), 0, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0020 : BasePool := (.node gPool2p45_pool45Part0018
    gPool2p45_pool45Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0021 : BasePool := (.node gPool2p45_pool45Part0017
    gPool2p45_pool45Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0022 : BasePool := (.leaf ⟨((5015, 1760,
    -2480), (-544, 5225, 2608), (2992, -2000, 4631)), 2, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0023 : BasePool := (.leaf ⟨((-2585, 220, 5260),
    (4708, 2719, 2200), (-2356, 5192, -1375)), 1, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0024 : BasePool := (.node gPool2p45_pool45Part0022
    gPool2p45_pool45Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0025 : BasePool := (.leaf ⟨((1955, -3910,
    -3910), (5290, 115, 2530), (-1610, -4370, 3565)), 1, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0026 : BasePool := (.leaf ⟨((1683, -5406, 1530),
    (306, 1683, 5610), (-5610, -1530, 765)), 0, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0027 : BasePool := (.node gPool2p45_pool45Part0025
    gPool2p45_pool45Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0028 : BasePool := (.node gPool2p45_pool45Part0024
    gPool2p45_pool45Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0029 : BasePool := (.node gPool2p45_pool45Part0021
    gPool2p45_pool45Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0030 : BasePool := (.node gPool2p45_pool45Part0014
    gPool2p45_pool45Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0031 : BasePool := (.leaf ⟨((-2355, 5310, -810), (2790,
    1965, 4770), (4590, 1530, -3315)), 0, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0032 : BasePool := (.leaf ⟨((2093,
    -5290, -1426), (-5474, -1955, -782), (230, 1610, -5635)), 1, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0033 : BasePool := (.node gPool2p45_pool45Part0031
    gPool2p45_pool45Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0034 : BasePool := (.leaf ⟨((2461, -5290, -598), (-1150,
    115, -5750), (5198, 2530, -989)), 4, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0035 : BasePool := (.leaf ⟨((-3145,
    4624, -1768), (-1360, 1207, 5576), (4760, 3400, 425)), 3, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0036 : BasePool := (.node gPool2p45_pool45Part0034
    gPool2p45_pool45Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0037 : BasePool := (.node gPool2p45_pool45Part0033
    gPool2p45_pool45Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0038 : BasePool := (.leaf ⟨((5085, 270, 2910), (-870,
    5715,
    990), (-2790, -1290, 4995)), 0, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0039 : BasePool := (.leaf ⟨((-5593,
    1700, -476), (-476, -2975, -5032), (-1700, -4760, 2975)), 2, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0040 : BasePool := (.node gPool2p45_pool45Part0038
    gPool2p45_pool45Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0041 : BasePool := (.leaf ⟨((5185, 2516, -1088), (2380,
    -5287, -884), (-1360, 340, -5695)), 3, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0042 : BasePool := (.leaf ⟨((-5085, -1530, 2490), (2370,
    765, 5310), (-1710, 5610, -45)), 0, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0043 : BasePool := (.node gPool2p45_pool45Part0041
    gPool2p45_pool45Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0044 : BasePool := (.node gPool2p45_pool45Part0040
    gPool2p45_pool45Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0045 : BasePool := (.node gPool2p45_pool45Part0037
    gPool2p45_pool45Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0046 : BasePool := (.leaf ⟨((5287, 2516, -340), (-2380,
    5185, 1360), (884, -1088, 5695)), 4, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0047 : BasePool := (.leaf ⟨((3383, -2720, -3944), (-544,
    -5015, 2992), (-4760, -1360, -3145)), 4, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0048 : BasePool := (.node gPool2p45_pool45Part0046
    gPool2p45_pool45Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0049 : BasePool := (.leaf ⟨((-4505, -340, 3740), (3140,
    -3545, 3460), (2060, 4660, 2905)), 4, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0050 : BasePool := (.leaf ⟨((4865, -3200, 700), (-3200,
    -4375, 2240), (-700, -2240, -5375)), 4, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0051 : BasePool := (.node gPool2p45_pool45Part0049
    gPool2p45_pool45Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0052 : BasePool := (.node gPool2p45_pool45Part0048
    gPool2p45_pool45Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0053 : BasePool := (.leaf ⟨((5735, 1060, -620), (980,
    -5735,
    -740), (-740, 620, -5785)), 4, 0, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0054 : BasePool := (.leaf ⟨((-935, 1220, 5660), (340,
    5735,
    -1180), (-5780, 140, -985)), 4, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0055 : BasePool := (.node gPool2p45_pool45Part0053
    gPool2p45_pool45Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0056 : BasePool := (.leaf ⟨((-5695, 940, -1040), (340,
    -3295, -4840), (-1360, -4760, 3145)), 4, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0057 : BasePool := (.leaf ⟨((-935, 5660, 1220), (-5780,
    -985, 140), (340, -1180, 5735)), 4, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0058 : BasePool := (.node gPool2p45_pool45Part0056
    gPool2p45_pool45Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0059 : BasePool := (.node gPool2p45_pool45Part0055
    gPool2p45_pool45Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0060 : BasePool := (.node gPool2p45_pool45Part0052
    gPool2p45_pool45Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0061 : BasePool := (.node gPool2p45_pool45Part0045
    gPool2p45_pool45Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0062 : BasePool := (.node gPool2p45_pool45Part0030
    gPool2p45_pool45Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0063 : BasePool := (.leaf ⟨((-3935, 3640, 2380), (-280,
    -3415, 4760), (4340,
    3080, 2465)), 1, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0064 : BasePool := (.leaf ⟨((4135, -4100, 700), (-3700,
    -3175, 3260), (-1900, -2740,
    -4825)), 1, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0065 : BasePool := (.node gPool2p45_pool45Part0063
    gPool2p45_pool45Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0066 : BasePool := (.leaf ⟨((1535, -3460, -4480), (-5380,
    -2335, -40), (-1760,
    4120, -3785)), 1, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0067 : BasePool := (.leaf ⟨((4865, -2980, 1360), (-2140,
    -4735, -2720), (2480, 1760,
    -5015)), 2, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0068 : BasePool := (.node gPool2p45_pool45Part0066
    gPool2p45_pool45Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0069 : BasePool := (.node gPool2p45_pool45Part0065
    gPool2p45_pool45Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0070 : BasePool := (.leaf ⟨((-415, -4580, -3640), (5540,
    865, -1720),
    (1880, -3560, 4265)), 3, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0071 : BasePool := (.leaf ⟨((3785, 2240, -3880), (-2720,
    5185, 340), (3560,
    1580, 4385)), 1, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0072 : BasePool := (.node gPool2p45_pool45Part0070
    gPool2p45_pool45Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0073 : BasePool := (.leaf ⟨((3785, -3880, 2240), (3560,
    4385, 1580), (-2720,
    340, 5185)), 1, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0074 : BasePool := (.leaf ⟨((-3815, 1540, -4180), (4180,
    -665, -4060), (-1540, -5620,
    -665)), 2, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0075 : BasePool := (.node gPool2p45_pool45Part0073
    gPool2p45_pool45Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0076 : BasePool := (.node gPool2p45_pool45Part0072
    gPool2p45_pool45Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0077 : BasePool := (.node gPool2p45_pool45Part0069
    gPool2p45_pool45Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0078 : BasePool := (.leaf ⟨((4825, 2740, -1900), (3260,
    -3175,
    3700), (700, -4100, -4135)), 2, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0079 : BasePool := (.leaf ⟨((5065, 2560, -1480), (2720,
    -5185, 340),
    (-1160, -980, -5665)), 2, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0080 : BasePool := (.node gPool2p45_pool45Part0078
    gPool2p45_pool45Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0081 : BasePool := (.leaf ⟨((-2665, -1040, 5120), (-4720,
    -1985,
    -2860), (2240, -5420, 65)), 3, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0082 : BasePool := (.leaf ⟨((765, -1530, -5610), (-2646,
    4947, -1710),
    (5178, 2754, -45)), 0, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0083 : BasePool := (.node gPool2p45_pool45Part0081
    gPool2p45_pool45Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0084 : BasePool := (.node gPool2p45_pool45Part0080
    gPool2p45_pool45Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0085 : BasePool := (.leaf ⟨((4995, 1290, -2790), (-2922,
    3645,
    -3546), (954, 4410, 3747)), 0, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0086 : BasePool := (.leaf ⟨((-2835, 4866, 1638), (-3570,
    -3213, 3366),
    (3690, 630, 4515)), 0, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0087 : BasePool := (.node gPool2p45_pool45Part0085
    gPool2p45_pool45Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0088 : BasePool := (.leaf ⟨((765, 4590, 3570), (990,
    -3651,
    4482),
    (5730, 18, -1251)), 0, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0089 : BasePool := (.leaf ⟨((-2835, 1638, 4866), (-3690,
    -4515, -630), (3570,
    -3366, 3213)), 0, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0090 : BasePool := (.node gPool2p45_pool45Part0088
    gPool2p45_pool45Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0091 : BasePool := (.node gPool2p45_pool45Part0087
    gPool2p45_pool45Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0092 : BasePool := (.node gPool2p45_pool45Part0084
    gPool2p45_pool45Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0093 : BasePool := (.node gPool2p45_pool45Part0077
    gPool2p45_pool45Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0094 : BasePool := (.leaf ⟨((-2975, 4760, -1700),
    (-4760, -1975, 2800), (1700, 2800, 4865)), 3, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0095 : BasePool := (.leaf ⟨((-627, 4014, 4230), (450,
    4275, -3990), (-5814, -102, -765)), 0, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0096 : BasePool := (.node gPool2p45_pool45Part0094
    gPool2p45_pool45Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0097 : BasePool := (.leaf ⟨((4797, 1950, -2754), (546,
    4275, 3978), (3330, -3510, 3315)), 0, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0098 : BasePool := (.leaf ⟨((-627, 4230, 4014), (-5814,
    -765,
    -102), (450, -3990, 4275)), 0, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0099 : BasePool := (.node gPool2p45_pool45Part0097
    gPool2p45_pool45Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0100 : BasePool := (.node gPool2p45_pool45Part0096
    gPool2p45_pool45Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0101 : BasePool := (.leaf ⟨((-4947, 3150, 54), (2754,
    4275, 2922), (1530, 2490, -5085)), 0, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0102 : BasePool := (.leaf ⟨((-3789, -3798, 2370), (-3402,
    4461,
    1710), (-2910, -270, -5085)), 0, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0103 : BasePool := (.node gPool2p45_pool45Part0101
    gPool2p45_pool45Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0104 : BasePool := (.leaf ⟨((45, -5310, -2490), (4734,
    -1437,
    3150), (-3462, -2034, 4275)), 0, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0105 : BasePool := (.leaf ⟨((4029, -3222, -2790), (-3978,
    -4221,
    -870), (-1530, 2490, -5085)), 0, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0106 : BasePool := (.node gPool2p45_pool45Part0104
    gPool2p45_pool45Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0107 : BasePool := (.node gPool2p45_pool45Part0103
    gPool2p45_pool45Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0108 : BasePool := (.node gPool2p45_pool45Part0100
    gPool2p45_pool45Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0109 : BasePool := (.leaf ⟨((-5715, -1314,
    -102), (-270, 723, 5814), (-1290, 5670, -765)), 0, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0110 : BasePool := (.leaf ⟨((-4125, -306, -4158),
    (-4050, 1683, 3894), (990, 5610, -1395)), 0, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0111 : BasePool := (.node gPool2p45_pool45Part0109
    gPool2p45_pool45Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0112 : BasePool := (.leaf ⟨((4275, -2034, -3462),
    (-3150, 1437, -4734), (2490, 5310, -45)), 0, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0113 : BasePool := (.leaf ⟨((-45, -3462, -4734), (2490,
    4275, -3150), (5310, -2034, 1437)), 0, 6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0114 : BasePool := (.node gPool2p45_pool45Part0112
    gPool2p45_pool45Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0115 : BasePool := (.node gPool2p45_pool45Part0111
    gPool2p45_pool45Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0116 : BasePool := (.leaf ⟨((3785, -3880,
    -2240), (3560, 4385, -1580), (2720, -340, 5185)), 2, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0117 : BasePool := (.leaf ⟨((2259, -4638, 2790),
    (3138, -1341, -4770), (4410, 3330, 1965)), 0, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0118 : BasePool := (.node gPool2p45_pool45Part0116
    gPool2p45_pool45Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0119 : BasePool := (.leaf ⟨((3747, -4410,
    -954), (-3546, -3645, 2922), (-2790, -1290, -4995)), 0, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0120 : BasePool := (.leaf ⟨((4221, 870,
    -3978), (2490, -5085, 1530), (-3222, -2790, -4029)), 0, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0121 : BasePool := (.node gPool2p45_pool45Part0119
    gPool2p45_pool45Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0122 : BasePool := (.node gPool2p45_pool45Part0118
    gPool2p45_pool45Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0123 : BasePool := (.node gPool2p45_pool45Part0115
    gPool2p45_pool45Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0124 : BasePool := (.node gPool2p45_pool45Part0108
    gPool2p45_pool45Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0125 : BasePool := (.node gPool2p45_pool45Part0093
    gPool2p45_pool45Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0126 : BasePool := (.node gPool2p45_pool45Part0062
    gPool2p45_pool45Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0127 : BasePool := (.leaf ⟨((-5661, 1398, -630), (-102,
    2061, 5490), (1530, 5310, -1965)),
    0, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0128 : BasePool := (.leaf ⟨((5283, 1194, 2250), (870,
    -5715,
    990), (2394, -558, -5325)), 0, 1, 14,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0129 : BasePool := (.node gPool2p45_pool45Part0127
    gPool2p45_pool45Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0130 : BasePool := (.leaf ⟨((4797, 1950, 2754), (546,
    4275,
    -3978), (-3330, 3510, 3315)), 0, 3, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0131 : BasePool := (.leaf ⟨((-2835, -3570, 3690), (-210,
    -4131, -4158), (5130, -2142, 1869)), 0, 5, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0132 : BasePool := (.node gPool2p45_pool45Part0130
    gPool2p45_pool45Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0133 : BasePool := (.node gPool2p45_pool45Part0129
    gPool2p45_pool45Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0134 : BasePool := (.leaf ⟨((4515, -2718, 2574), (-1710,
    -5085, -2370), (3330, 1074,
    -4707)), 0, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0135 : BasePool := (.leaf ⟨((5185, 2380, 1360), (-1708,
    5081, -2380), (-2144, 1708,
    5185)), 1, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0136 : BasePool := (.node gPool2p45_pool45Part0134
    gPool2p45_pool45Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0137 : BasePool := (.leaf ⟨((-2377, -136, 5360), (3064,
    4777, 1480), (-4400, 3400,
    -1865)), 1, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0138 : BasePool := (.leaf ⟨((-1601, 5632, 340), (-4400,
    -1025, -3740), (-3532, -1276,
    4505)), 1, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0139 : BasePool := (.node gPool2p45_pool45Part0137
    gPool2p45_pool45Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0140 : BasePool := (.node gPool2p45_pool45Part0136
    gPool2p45_pool45Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0141 : BasePool := (.node gPool2p45_pool45Part0133
    gPool2p45_pool45Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0142 : BasePool := (.leaf ⟨((-3383, 4456, -1760), (-3944,
    -1367,
    4120), (2720, 3560, 3785)), 1, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0143 : BasePool := (.leaf ⟨((4505, -3460, 1460), (2788,
    4609, 2320),
    (-2516, -1088, 5185)), 1, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0144 : BasePool := (.node gPool2p45_pool45Part0142
    gPool2p45_pool45Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0145 : BasePool := (.leaf ⟨((1831, -5420, -1292), (5492,
    1985,
    -544), (940, -1040, 5695)), 1, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0146 : BasePool := (.leaf ⟨((4415, -3040, -2380), (3824,
    2945, 3332),
    (-532, -4060, 4199)), 1, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0147 : BasePool := (.node gPool2p45_pool45Part0145
    gPool2p45_pool45Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0148 : BasePool := (.node gPool2p45_pool45Part0144
    gPool2p45_pool45Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0149 : BasePool := (.leaf ⟨((4639, 3400, -1148), (952,
    -2975,
    -4964), (-3460, 3740, -2905)), 1, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0150 : BasePool := (.leaf ⟨((-1601, 340, 5632), (3532,
    -4505, 1276),
    (4400, 3740, 1025)), 1, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0151 : BasePool := (.node gPool2p45_pool45Part0149
    gPool2p45_pool45Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0152 : BasePool := (.leaf ⟨((-3383, -1760, 4456), (-2720,
    -3785,
    -3560), (3944, -4120, 1367)), 1, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0153 : BasePool := (.leaf ⟨((-1207, -1360, 5576), (-2480,
    -5015,
    -1760), (5176, -2720, 457)), 1, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0154 : BasePool := (.node gPool2p45_pool45Part0152
    gPool2p45_pool45Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0155 : BasePool := (.node gPool2p45_pool45Part0151
    gPool2p45_pool45Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0156 : BasePool := (.node gPool2p45_pool45Part0148
    gPool2p45_pool45Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0157 : BasePool := (.node gPool2p45_pool45Part0141
    gPool2p45_pool45Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0158 : BasePool := (.leaf ⟨((-1025,
    -1760, 5500), (3344, -4735, -892), (4708, 2980, 1831)), 1, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0159 : BasePool := (.leaf ⟨((4895, 3140,
    -760), (-3196, 4505, -1972), (-472, 2060, 5471)), 1, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0160 : BasePool := (.node gPool2p45_pool45Part0158
    gPool2p45_pool45Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0161 : BasePool := (.leaf ⟨((-4993,
    -2800, -1276), (-3040, 4865, 1220), (476, 1700, -5593)), 1, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0162 : BasePool := (.leaf ⟨((-745, -4960,
    -3040), (2144, 2615, -4792), (5408, -1720, 1481)), 1, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0163 : BasePool := (.node gPool2p45_pool45Part0161
    gPool2p45_pool45Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0164 : BasePool := (.node gPool2p45_pool45Part0160
    gPool2p45_pool45Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0165 : BasePool := (.leaf ⟨((-3145, 3440, 3560), (-4624,
    -535, -3568), (-1768, -4720, 2999)), 1, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0166 : BasePool := (.leaf ⟨((-1207, 5576, -1360), (5176,
    457, -2720), (-2480, -1760, -5015)), 1, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0167 : BasePool := (.node gPool2p45_pool45Part0165
    gPool2p45_pool45Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0168 : BasePool := (.leaf ⟨((4895, -760, 3140), (-472,
    5471,
    2060), (-3196, -1972, 4505)), 1, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0169 : BasePool := (.leaf ⟨((-745, -3040, -4960), (5408,
    1481, -1720), (2144, -4792, 2615)), 1, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0170 : BasePool := (.node gPool2p45_pool45Part0168
    gPool2p45_pool45Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0171 : BasePool := (.node gPool2p45_pool45Part0167
    gPool2p45_pool45Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0172 : BasePool := (.node gPool2p45_pool45Part0164
    gPool2p45_pool45Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0173 : BasePool := (.leaf ⟨((-5695, -940, 1040), (-1292,
    1831, -5420), (544, -5492, -1985)), 1, 4,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0174 : BasePool := (.leaf ⟨((-2615, 4000, 3400), (4960,
    3127, 136), (-1720, 2936, -4777)), 1, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0175 : BasePool := (.node gPool2p45_pool45Part0173
    gPool2p45_pool45Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0176 : BasePool := (.leaf ⟨((3415, 280, -4760), (-280,
    -5833, -544), (-4760, 544, -3383)), 1, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0177 : BasePool := (.leaf ⟨((935, -3196, -4828), (-5660,
    -1535, -80), (-1220, 4672, -3329)), 1, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0178 : BasePool := (.node gPool2p45_pool45Part0176
    gPool2p45_pool45Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0179 : BasePool := (.node gPool2p45_pool45Part0175
    gPool2p45_pool45Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0180 : BasePool := (.leaf ⟨((-5785, 740, 620), (220,
    -2657,
    5224), (940, 5176, 2593)), 1, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0181 : BasePool := (.leaf ⟨((4895, -1348, 2936), (3140,
    3239, -3748), (-760, 4700, 3425)), 1, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0182 : BasePool := (.node gPool2p45_pool45Part0180
    gPool2p45_pool45Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0183 : BasePool := (.leaf ⟨((5695, 268, -1376), (340,
    -5849,
    268), (-1360, -340, -5695)), 1, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0184 : BasePool := (.leaf ⟨((4895, -3196, -472), (3140,
    4505, 2060), (-760, -1972, 5471)), 1, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0185 : BasePool := (.node gPool2p45_pool45Part0183
    gPool2p45_pool45Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0186 : BasePool := (.node gPool2p45_pool45Part0182
    gPool2p45_pool45Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0187 : BasePool := (.node gPool2p45_pool45Part0179
    gPool2p45_pool45Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0188 : BasePool := (.node gPool2p45_pool45Part0172
    gPool2p45_pool45Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0189 : BasePool := (.node gPool2p45_pool45Part0157
    gPool2p45_pool45Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0190 : BasePool := (.leaf ⟨((3415, -4760, 280), (4760,
    3383,
    -544), (280, 544,
    5833)), 1, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0191 : BasePool := (.leaf ⟨((3425, -4216, -2212), (4760,
    2975, 1700), (-100, -2788, 5159)),
    1, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0192 : BasePool := (.node gPool2p45_pool45Part0190
    gPool2p45_pool45Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0193 : BasePool := (.leaf ⟨((935, -4828, -3196), (-1220,
    -3329, 4672), (-5660, -80, -1535)),
    1, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0194 : BasePool := (.leaf ⟨((4895, 2936, -1348), (760,
    -3425, -4700), (-3140, 3748, -3239)), 1, 6,
    8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0195 : BasePool := (.node gPool2p45_pool45Part0193
    gPool2p45_pool45Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0196 : BasePool := (.node gPool2p45_pool45Part0192
    gPool2p45_pool45Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0197 : BasePool := (.leaf ⟨((5735, -892, -844), (1180,
    5119,
    2608), (340, -2720, 5185)),
    1, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0198 : BasePool := (.leaf ⟨((5695, -1376, 268), (-1360,
    -5695, -340), (340, 268, -5849)), 1, 6, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0199 : BasePool := (.node gPool2p45_pool45Part0197
    gPool2p45_pool45Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0200 : BasePool := (.leaf ⟨((-5119, -892, -2720), (-1180,
    5735, 340), (2608, 844, -5185)), 2, 1, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0201 : BasePool := (.leaf ⟨((-1249, 3068, 4840), (3460,
    -3545, 3140), (4568, 3524, -1055)), 2, 1, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0202 : BasePool := (.node gPool2p45_pool45Part0200
    gPool2p45_pool45Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0203 : BasePool := (.node gPool2p45_pool45Part0199
    gPool2p45_pool45Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0204 : BasePool := (.node gPool2p45_pool45Part0196
    gPool2p45_pool45Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0205 : BasePool := (.leaf ⟨((2023, -236, -5500), (-5236,
    1727, -2000), (1700, 5600,
    385)), 2, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0206 : BasePool := (.leaf ⟨((-5503, -700, -1904), (1820,
    -4135, -3740), (-896, -4100,
    4097)), 2, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0207 : BasePool := (.node gPool2p45_pool45Part0205
    gPool2p45_pool45Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0208 : BasePool := (.leaf ⟨((-2401, 1820, 5032), (4132,
    4135, 476), (-3400, 3740,
    -2975)), 2, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0209 : BasePool := (.leaf ⟨((5735, 140, -1220), (436,
    5215,
    2648), (1148, -2680, 5089)),
    2, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0210 : BasePool := (.node gPool2p45_pool45Part0208
    gPool2p45_pool45Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0211 : BasePool := (.node gPool2p45_pool45Part0207
    gPool2p45_pool45Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0212 : BasePool := (.leaf ⟨((-1993, 3080, 4576), (3080,
    -3415, 3640), (4576, 3640,
    -457)), 2, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0213 : BasePool := (.leaf ⟨((4097, 3740, -1904), (-4100,
    4135, -700), (896, 1820, 5503)),
    2, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0214 : BasePool := (.node gPool2p45_pool45Part0212
    gPool2p45_pool45Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0215 : BasePool := (.leaf ⟨((3425, -760, -4700), (-2936,
    -4895, -1348), (-3748, 3140,
    -3239)), 2, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0216 : BasePool := (.leaf ⟨((-4777, -1720, -2936),
    (-3400,
    2615, 4000), (136, 4960,
    -3127)), 2, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0217 : BasePool := (.node gPool2p45_pool45Part0215
    gPool2p45_pool45Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0218 : BasePool := (.node gPool2p45_pool45Part0214
    gPool2p45_pool45Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0219 : BasePool := (.node gPool2p45_pool45Part0211
    gPool2p45_pool45Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0220 : BasePool := (.node gPool2p45_pool45Part0204
    gPool2p45_pool45Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0221 : BasePool := (.leaf ⟨((4063, -620, 4184), (340,
    -5735, -1180), (4216, 1060, -3937)), 2, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0222 : BasePool := (.leaf ⟨((-5441, 1900, 1088), (2188,
    4825,
    2516), (-80, 2740, -5185)), 2, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0223 : BasePool := (.node gPool2p45_pool45Part0221
    gPool2p45_pool45Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0224 : BasePool := (.leaf ⟨((-4169, -1040, 3992), (-2992,
    -3145, -3944), (2840, -4840, 1705)), 2, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0225 : BasePool := (.leaf ⟨((2215, -3860, -3820), (-1844,
    -4415, 3392), (-5108, -80, -2881)), 2, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0226 : BasePool := (.node gPool2p45_pool45Part0224
    gPool2p45_pool45Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0227 : BasePool := (.node gPool2p45_pool45Part0223
    gPool2p45_pool45Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0228 : BasePool := (.leaf ⟨((-4385, -3560,
    1580), (-2056, 95, -5492), (3308, -4660, -1319)), 2, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0229 : BasePool := (.leaf ⟨((-3671, 1480, 4328),
    (-2872, -5065, -704), (3560, -2560, 3895)), 2, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0230 : BasePool := (.node gPool2p45_pool45Part0228
    gPool2p45_pool45Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0231 : BasePool := (.leaf ⟨((5185, 1360,
    -2380), (224, 4865, 3268), (2732, -2980, 4249)), 2, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0232 : BasePool := (.leaf ⟨((5665, -1160, 980),
    (616, 5215, 2612), (-1388, -2420, 5159)), 2, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0233 : BasePool := (.node gPool2p45_pool45Part0231
    gPool2p45_pool45Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0234 : BasePool := (.node gPool2p45_pool45Part0230
    gPool2p45_pool45Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0235 : BasePool := (.node gPool2p45_pool45Part0227
    gPool2p45_pool45Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0236 : BasePool := (.leaf ⟨((4183, -1880, 3656), (3560,
    4265, -1880), (-2056, 3560, 4183)), 2, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0237 : BasePool := (.leaf ⟨((-2615, -320, 5240), (-1600,
    -5527, -1136), (5000, -1936, 2377)), 2, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0238 : BasePool := (.node gPool2p45_pool45Part0236
    gPool2p45_pool45Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0239 : BasePool := (.leaf ⟨((-4865, 700, 3200), (2140,
    5017,
    2156), (-2480, 2956, -4417)), 2, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0240 : BasePool := (.leaf ⟨((3895, -4184, -1312), (-3160,
    -3895, 3040), (-3040, -1312, -4841)), 2, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0241 : BasePool := (.node gPool2p45_pool45Part0239
    gPool2p45_pool45Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0242 : BasePool := (.node gPool2p45_pool45Part0238
    gPool2p45_pool45Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0243 : BasePool := (.leaf ⟨((-865, 4700, 3400), (4700,
    -1447, 3196), (3400, 3196, -3553)), 2, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0244 : BasePool := (.leaf ⟨((-5855, -296, -172), (-40,
    -2335, 5380), (-340, 5372, 2329)), 2, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0245 : BasePool := (.node gPool2p45_pool45Part0243
    gPool2p45_pool45Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0246 : BasePool := (.leaf ⟨((-4865, -2876, 1568), (2140,
    -665, 5420), (-2480, 5068, 1601)), 2, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0247 : BasePool := (.leaf ⟨((5081, 1708, -2380), (-2380,
    5185, -1360), (1708, 2144, 5185)), 3, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0248 : BasePool := (.node gPool2p45_pool45Part0246
    gPool2p45_pool45Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0249 : BasePool := (.node gPool2p45_pool45Part0245
    gPool2p45_pool45Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0250 : BasePool := (.node gPool2p45_pool45Part0242
    gPool2p45_pool45Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0251 : BasePool := (.node gPool2p45_pool45Part0235
    gPool2p45_pool45Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0252 : BasePool := (.node gPool2p45_pool45Part0220
    gPool2p45_pool45Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0253 : BasePool := (.node gPool2p45_pool45Part0189
    gPool2p45_pool45Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0254 : BasePool := (.node gPool2p45_pool45Part0126
    gPool2p45_pool45Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0255 : BasePool := (.leaf ⟨((-5503, -1904, -700), (896,
    -4097, 4100),
    (-1820, 3740, 4135)), 3, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0256 : BasePool := (.leaf ⟨((-2401, 5032, 1820), (-3400,
    -2975, 3740), (4132,
    476, 4135)), 3, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0257 : BasePool := (.node gPool2p45_pool45Part0255
    gPool2p45_pool45Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0258 : BasePool := (.leaf ⟨((-2527, 5164, 1160), (-4564,
    -2777, 2420), (2680,
    140, 5215)), 3, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0259 : BasePool := (.leaf ⟨((4097, -1904, 3740), (896,
    5503,
    1820), (-4100, -700,
    4135)), 3, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0260 : BasePool := (.node gPool2p45_pool45Part0258
    gPool2p45_pool45Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0261 : BasePool := (.node gPool2p45_pool45Part0257
    gPool2p45_pool45Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0262 : BasePool := (.leaf ⟨((3425, -4700, -760), (-3748,
    -3239, 3140),
    (-2936, -1348, -4895)), 3, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0263 : BasePool := (.leaf ⟨((4063, 4184, -620), (4216,
    -3937, 1060), (340,
    -1180, -5735)), 3, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0264 : BasePool := (.node gPool2p45_pool45Part0262
    gPool2p45_pool45Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0265 : BasePool := (.leaf ⟨((457, 2720, 5176), (-1760,
    5015,
    -2480),
    (-5576, -1360, 1207)), 3, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0266 : BasePool := (.leaf ⟨((2023, -5500, -236), (-1700,
    -385, -5600), (5236,
    2000, -1727)), 3, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0267 : BasePool := (.node gPool2p45_pool45Part0265
    gPool2p45_pool45Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0268 : BasePool := (.node gPool2p45_pool45Part0264
    gPool2p45_pool45Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0269 : BasePool := (.node gPool2p45_pool45Part0261
    gPool2p45_pool45Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0270 : BasePool := (.leaf ⟨((-4169, 3992, -1040), (-2840,
    -1705, 4840), (2992, 3944, 3145)), 3, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0271 : BasePool := (.leaf ⟨((-3671, 4328, 1480), (-3560,
    -3895,
    2560), (2872, 704, 5065)), 3, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0272 : BasePool := (.node gPool2p45_pool45Part0270
    gPool2p45_pool45Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0273 : BasePool := (.leaf ⟨((-2239, -3248, 4340), (4480,
    1535,
    3460), (-3052, 4636, 1895)), 3, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0274 : BasePool := (.leaf ⟨((2215, -3820, -3860), (-5108,
    -2881, -80),
    (-1844, 3392, -4415)), 3, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0275 : BasePool := (.node gPool2p45_pool45Part0273
    gPool2p45_pool45Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0276 : BasePool := (.node gPool2p45_pool45Part0272
    gPool2p45_pool45Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0277 : BasePool := (.leaf ⟨((4183, 3656, -1880), (2056,
    -4183, -3560), (-3560, 1880, -4265)), 3, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0278 : BasePool := (.leaf ⟨((935, -5780, -340), (-5588,
    -991,
    1480), (-1516, 88, -5665)), 3, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0279 : BasePool := (.node gPool2p45_pool45Part0277
    gPool2p45_pool45Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0280 : BasePool := (.leaf ⟨((-5735, -1132, -476), (-980,
    2849,
    5032), (-740, 5000, -2975)), 3, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0281 : BasePool := (.leaf ⟨((4825, -3028, 1396), (-1900,
    -479, 5528),
    (-2740, -5000, -1375)), 3, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0282 : BasePool := (.node gPool2p45_pool45Part0280
    gPool2p45_pool45Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0283 : BasePool := (.node gPool2p45_pool45Part0279
    gPool2p45_pool45Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0284 : BasePool := (.node gPool2p45_pool45Part0276
    gPool2p45_pool45Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0285 : BasePool := (.node gPool2p45_pool45Part0269
    gPool2p45_pool45Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0286 : BasePool := (.leaf ⟨((5815, -760,
    -80), (-760, -5687, -1216), (80, 1216, -5737)), 3, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0287 : BasePool := (.leaf ⟨((-4865, 1568, -2876),
    (-2480, 1601, 5068), (2140, 5420, -665)), 3, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0288 : BasePool := (.node gPool2p45_pool45Part0286
    gPool2p45_pool45Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0289 : BasePool := (.leaf ⟨((-5855, -172, -296),
    (-340, 2329, 5372), (-40, 5380, -2335)), 3, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0290 : BasePool := (.leaf ⟨((3935, -1484, 4088), (4340,
    985, -3820), (280, 5588, 1759)), 3, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0291 : BasePool := (.node gPool2p45_pool45Part0289
    gPool2p45_pool45Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0292 : BasePool := (.node gPool2p45_pool45Part0288
    gPool2p45_pool45Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0293 : BasePool := (.leaf ⟨((4895, 2968, -1276),
    (-2840, 2849, -4268), (-1540, 4180, 3815)), 3, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0294 : BasePool := (.leaf ⟨((-2975, 4964, 952),
    (-3740, -2905, 3460), (3400, 1148, 4639)), 3, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0295 : BasePool := (.node gPool2p45_pool45Part0293
    gPool2p45_pool45Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0296 : BasePool := (.leaf ⟨((-4505, 3644,
    -908), (-3740, -4225, 1600), (340, 1808, 5569)), 3, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0297 : BasePool := (.leaf ⟨((-5065, -2720, 1160),
    (2720, -3383, 3944), (-1160, 3944, 4183)), 3, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0298 : BasePool := (.node gPool2p45_pool45Part0296
    gPool2p45_pool45Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0299 : BasePool := (.node gPool2p45_pool45Part0295
    gPool2p45_pool45Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0300 : BasePool := (.node gPool2p45_pool45Part0292
    gPool2p45_pool45Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0301 : BasePool := (.leaf ⟨((385, -5500, -2000), (4900,
    -793, 3124), (-3200, -1876, 4543)), 3, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0302 : BasePool := (.leaf ⟨((-4375, 3712, -1216), (-3200,
    -2359, 4312), (2240, 3880, 3785)), 3, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0303 : BasePool := (.node gPool2p45_pool45Part0301
    gPool2p45_pool45Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0304 : BasePool := (.leaf ⟨((-2615, 5240, -320), (5000,
    2377, -1936), (-1600, -1136, -5527)), 3, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0305 : BasePool := (.leaf ⟨((4841, 1888, -2720), (2720,
    -5015, 1360), (-1888, -2384, -5015)), 4, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0306 : BasePool := (.node gPool2p45_pool45Part0304
    gPool2p45_pool45Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0307 : BasePool := (.node gPool2p45_pool45Part0303
    gPool2p45_pool45Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0308 : BasePool := (.leaf ⟨((4063, -4216, -340), (4184,
    3937, 1180), (-620, -1060, 5735)), 4, 1, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0309 : BasePool := (.leaf ⟨((359, 5812, 700), (5420, -65,
    -2240), (-2212, 784, -5375)), 4, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0310 : BasePool := (.node gPool2p45_pool45Part0308
    gPool2p45_pool45Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0311 : BasePool := (.leaf ⟨((5735, 340, 1180), (844,
    -5185,
    -2608), (892, 2720, -5119)), 4, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0312 : BasePool := (.leaf ⟨((2023, 1700, -5236), (5500,
    -385, 2000), (236, -5600, -1727)), 4, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0313 : BasePool := (.node gPool2p45_pool45Part0311
    gPool2p45_pool45Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0314 : BasePool := (.node gPool2p45_pool45Part0310
    gPool2p45_pool45Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0315 : BasePool := (.node gPool2p45_pool45Part0307
    gPool2p45_pool45Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0316 : BasePool := (.node gPool2p45_pool45Part0300
    gPool2p45_pool45Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0317 : BasePool := (.node gPool2p45_pool45Part0285
    gPool2p45_pool45Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0318 : BasePool := (.leaf ⟨((5735, -140, -1220), (-436,
    5215, -2648), (1148,
    2680, 5089)), 4, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0319 : BasePool := (.leaf ⟨((2303, -5360, 604), (4480,
    1535,
    -3460), (3004, 1820,
    4697)), 4, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0320 : BasePool := (.node gPool2p45_pool45Part0318
    gPool2p45_pool45Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0321 : BasePool := (.leaf ⟨((359, 700, 5812), (-2212,
    -5375,
    784), (5420, -2240,
    -65)), 4, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0322 : BasePool := (.leaf ⟨((-5567, 1760, -556), (-80,
    1535,
    5660), (1844, 5380, -1433)),
    4, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0323 : BasePool := (.node gPool2p45_pool45Part0321
    gPool2p45_pool45Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0324 : BasePool := (.node gPool2p45_pool45Part0320
    gPool2p45_pool45Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0325 : BasePool := (.leaf ⟨((-935, 4940, 3020), (-5644,
    -95,
    -1592), (-1292,
    -3160, 4769)), 4, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0326 : BasePool := (.leaf ⟨((-1921, 2980, 4672), (-5372,
    -2215, -796), (1360, -4540,
    3455)), 4, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0327 : BasePool := (.node gPool2p45_pool45Part0325
    gPool2p45_pool45Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0328 : BasePool := (.leaf ⟨((1375, -5260, -2200), (-2356,
    -2585, 4708), (-5192,
    -220, -2719)), 4, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0329 : BasePool := (.leaf ⟨((-4639, 3580, -248), (452,
    985,
    5764), (3560, 4540,
    -1055)), 4, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0330 : BasePool := (.node gPool2p45_pool45Part0328
    gPool2p45_pool45Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0331 : BasePool := (.node gPool2p45_pool45Part0327
    gPool2p45_pool45Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0332 : BasePool := (.node gPool2p45_pool45Part0324
    gPool2p45_pool45Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0333 : BasePool := (.leaf ⟨((-4223, -3580, -1936), (220,
    2585,
    -5260), (4064, -3860, -1727)), 4, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0334 : BasePool := (.leaf ⟨((2975, -1700, -4760), (-3932,
    -4249,
    -940), (-3176, 3668, -3295)), 4, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0335 : BasePool := (.node gPool2p45_pool45Part0333
    gPool2p45_pool45Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0336 : BasePool := (.leaf ⟨((2593, -5224, 620), (-5176,
    -2657, -740), (940, -220, -5785)), 4, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0337 : BasePool := (.leaf ⟨((-4223, -1936, -3580),
    (-4064,
    1727, 3860), (-220, 5260, -2585)), 4, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0338 : BasePool := (.node gPool2p45_pool45Part0336
    gPool2p45_pool45Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0339 : BasePool := (.node gPool2p45_pool45Part0335
    gPool2p45_pool45Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0340 : BasePool := (.leaf ⟨((-5185, -2516,
    -1088), (-1460, 4505, -3460), (2320, -2788, -4609)), 4, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0341 : BasePool := (.leaf ⟨((3175, 1004,
    -4828), (2740, 4415, 2720), (4100, -3728, 1921)), 4, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0342 : BasePool := (.node gPool2p45_pool45Part0340
    gPool2p45_pool45Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0343 : BasePool := (.leaf ⟨((415, -5560,
    1820), (3640, -1183, -4444), (4580, 1444, 3367)), 4, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0344 : BasePool := (.leaf ⟨((1055, 124, -5768),
    (3260, 4825, 700), (4760, -3332, 799)), 4, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0345 : BasePool := (.node gPool2p45_pool45Part0343
    gPool2p45_pool45Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0346 : BasePool := (.node gPool2p45_pool45Part0342
    gPool2p45_pool45Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0347 : BasePool := (.node gPool2p45_pool45Part0339
    gPool2p45_pool45Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0348 : BasePool := (.node gPool2p45_pool45Part0332
    gPool2p45_pool45Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0349 : BasePool := (.leaf ⟨((5215, -616, 2612), (1160,
    5665,
    -980), (-2420, 1388, 5159)), 4, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0350 : BasePool := (.leaf ⟨((-3545, 3068, 3524), (3460,
    -1249, 4568), (3140, 4840, -1055)), 4, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0351 : BasePool := (.node gPool2p45_pool45Part0349
    gPool2p45_pool45Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0352 : BasePool := (.leaf ⟨((-1255, 5596, 1228), (5540,
    865,
    1720), (1460, 1528, -5471)), 4, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0353 : BasePool := (.leaf ⟨((3455, -3812, -2816), (3260,
    4441, -2012), (3440, -380, 4735)), 4, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0354 : BasePool := (.node gPool2p45_pool45Part0352
    gPool2p45_pool45Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0355 : BasePool := (.node gPool2p45_pool45Part0351
    gPool2p45_pool45Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0356 : BasePool := (.leaf ⟨((-4865, 224, -3268), (1360,
    -5185, -2380), (-2980, -2732, 4249)), 4, 5, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0357 : BasePool := (.leaf ⟨((-4865, 1700, -2800), (-1220,
    -5593, -1276), (-3040, -476, 4993)), 4, 6, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0358 : BasePool := (.node gPool2p45_pool45Part0356
    gPool2p45_pool45Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0359 : BasePool := (.leaf ⟨((3175, -4828, 1004), (-4100,
    -1921, 3728), (-2740, -2720, -4415)), 4, 6,
    3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0360 : BasePool := (.leaf ⟨((-5735, 1220, 140), (740,
    3967,
    -4256), (-980, -4144, -4033)), 4, 6, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0361 : BasePool := (.node gPool2p45_pool45Part0359
    gPool2p45_pool45Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0362 : BasePool := (.node gPool2p45_pool45Part0358
    gPool2p45_pool45Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0363 : BasePool := (.node gPool2p45_pool45Part0355
    gPool2p45_pool45Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0364 : BasePool := (.leaf ⟨((-3545, 3524, 3068), (3140,
    -1055, 4840), (3460, 4568,
    -1249)), 4, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0365 : BasePool := (.leaf ⟨((5185, 2636, 752), (-340,
    2215,
    -5420), (-2720, 4748, 2111)),
    4, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0366 : BasePool := (.node gPool2p45_pool45Part0364
    gPool2p45_pool45Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0367 : BasePool := (.leaf ⟨((1955, -3910, -3910), (5474,
    1955, 782), (782, -3910, 4301)),
    1, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0368 : BasePool := (.leaf ⟨((1955, 5290, 1610), (3910,
    -115,
    -4370), (-3910, 2530, -3565)), 3, 0,
    18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0369 : BasePool := (.node gPool2p45_pool45Part0367
    gPool2p45_pool45Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0370 : BasePool := (.node gPool2p45_pool45Part0366
    gPool2p45_pool45Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0371 : BasePool := (.leaf ⟨((4063, 340, -4216), (-2516,
    -4505, -2788), (-3400, 3740,
    -2975)), 2, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0372 : BasePool := (.leaf ⟨((4063, -4216, 340), (-3400,
    -2975, 3740), (-2516, -2788,
    -4505)), 3, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0373 : BasePool := (.node gPool2p45_pool45Part0371
    gPool2p45_pool45Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0374 : BasePool := (.leaf ⟨((-289, -952, -5780), (5848,
    289,
    -340), (340, -5780,
    935)), 2, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0375 : BasePool := (.leaf ⟨((-833, -544, -5780), (1360,
    -5695, 340), (-5644, -1292, 935)), 3,
    1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0376 : BasePool := (.node gPool2p45_pool45Part0374
    gPool2p45_pool45Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0377 : BasePool := (.node gPool2p45_pool45Part0373
    gPool2p45_pool45Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0378 : BasePool := (.node gPool2p45_pool45Part0370
    gPool2p45_pool45Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0379 : BasePool := (.node gPool2p45_pool45Part0363
    gPool2p45_pool45Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0380 : BasePool := (.node gPool2p45_pool45Part0348
    gPool2p45_pool45Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0381 : BasePool := (.node gPool2p45_pool45Part0317
    gPool2p45_pool45Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0382 : BasePool := (.leaf ⟨((3315, -4590, 1530), (4770,
    3411, -102), (-810, 1302, 5661)), 0, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0383 : BasePool := (.leaf ⟨((1705, -4840, 2840), (5560,
    1055,
    -1540), (760, 3140, 4895)), 4, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0384 : BasePool := (.node gPool2p45_pool45Part0382
    gPool2p45_pool45Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0385 : BasePool := (.leaf ⟨((-5661, 102, -1530), (1302,
    3411,
    -4590), (810, -4770, -3315)), 0, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0386 : BasePool := (.leaf ⟨((243, 630, -5826), (5526,
    -1965,
    18),
    (-1950, -5490, -675)), 0, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0387 : BasePool := (.node gPool2p45_pool45Part0385
    gPool2p45_pool45Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0388 : BasePool := (.node gPool2p45_pool45Part0384
    gPool2p45_pool45Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0389 : BasePool := (.leaf ⟨((-3785, -3560, -2720),
    (-4120,
    1367, 3944), (-1760, 4456, -3383)), 1, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0390 : BasePool := (.leaf ⟨((-2137, -3316, -4340), (4916,
    863,
    -3080), (2380, -4760, 2465)), 2, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0391 : BasePool := (.node gPool2p45_pool45Part0389
    gPool2p45_pool45Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0392 : BasePool := (.leaf ⟨((-3239, -2252, 4340), (-3820,
    4415, -560), (-3052, -3136, -3905)), 2, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0393 : BasePool := (.leaf ⟨((-2849, -5000, -1132), (5032,
    -2975, 476), (-980, -740, 5735)), 2, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0394 : BasePool := (.node gPool2p45_pool45Part0392
    gPool2p45_pool45Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0395 : BasePool := (.node gPool2p45_pool45Part0391
    gPool2p45_pool45Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0396 : BasePool := (.node gPool2p45_pool45Part0388
    gPool2p45_pool45Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0397 : BasePool := (.leaf ⟨((665, 5756,
    -908), (-1540, 1055, 5560), (5620, -392, 1631)), 2, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0398 : BasePool := (.leaf ⟨((2975, 3932, -3176),
    (-1700, 4249, 3668), (4760, -940, 3295)), 2, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0399 : BasePool := (.node gPool2p45_pool45Part0397
    gPool2p45_pool45Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0400 : BasePool := (.leaf ⟨((-2849, -1132,
    -5000), (-980, 5735, -740), (5032, 476, -2975)), 3, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0401 : BasePool := (.leaf ⟨((-2137, -4340, -3316),
    (-2380, -2465, 4760), (-4916, 3080, -863)), 3, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0402 : BasePool := (.node gPool2p45_pool45Part0400
    gPool2p45_pool45Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0403 : BasePool := (.node gPool2p45_pool45Part0399
    gPool2p45_pool45Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0404 : BasePool := (.leaf ⟨((665,
    -908, 5756), (5620, 1631, -392), (-1540, 5560, 1055)), 3, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0405 : BasePool := (.leaf ⟨((2975, -3176,
    3932), (4760, 3295, -940), (-1700, 3668, 4249)), 3, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0406 : BasePool := (.node gPool2p45_pool45Part0404
    gPool2p45_pool45Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0407 : BasePool := (.leaf ⟨((2431, -1600,
    -5092), (-2992, 4225, -2756), (4420, 3740, 935)), 4, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0408 : BasePool := (.leaf ⟨((2215, 5108, 1844),
    (-3820, 2881, -3392), (-3860, 80, 4415)), 4, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0409 : BasePool := (.node gPool2p45_pool45Part0407
    gPool2p45_pool45Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0410 : BasePool := (.node gPool2p45_pool45Part0406
    gPool2p45_pool45Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0411 : BasePool := (.node gPool2p45_pool45Part0403
    gPool2p45_pool45Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0412 : BasePool := (.node gPool2p45_pool45Part0396
    gPool2p45_pool45Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0413 : BasePool := (.leaf ⟨((1025, 5632, 1276), (4400,
    -1601, 3532), (3740, 340, -4505)), 4, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0414 : BasePool := (.leaf ⟨((5015,
    -1760, -2480), (2720, 457, 5176), (-1360, -5576, 1207)), 4, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0415 : BasePool := (.node gPool2p45_pool45Part0413
    gPool2p45_pool45Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0416 : BasePool := (.leaf ⟨((-4063, 3400, 2516), (4216,
    2975, 2788), (340, 3740, -4505)), 3, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0417 : BasePool := (.leaf ⟨((-1705,
    -5560, 760), (-4840, 1055, -3140), (2840, -1540, -4895)), 2, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0418 : BasePool := (.node gPool2p45_pool45Part0416
    gPool2p45_pool45Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0419 : BasePool := (.node gPool2p45_pool45Part0415
    gPool2p45_pool45Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0420 : BasePool := (.leaf ⟨((1955, 5290, -1610), (-5474,
    2093, 230), (782, 1426, 5635)), 4, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0421 : BasePool := (.leaf ⟨((4029,
    3978, 1530), (-1530, 3315, -4590), (-3978, 2754, 3315)), 0, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0422 : BasePool := (.node gPool2p45_pool45Part0420
    gPool2p45_pool45Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0423 : BasePool := (.leaf ⟨((3565,
    4370, -1610), (-4646, 3197, -1610), (-322, 2254, 5405)), 3, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0424 : BasePool := (.leaf ⟨((-2431, 3808,
    -3740), (2992, -2431, -4420), (-4420, -3740, -935)), 4, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0425 : BasePool := (.node gPool2p45_pool45Part0423
    gPool2p45_pool45Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0426 : BasePool := (.node gPool2p45_pool45Part0422
    gPool2p45_pool45Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0427 : BasePool := (.node gPool2p45_pool45Part0419
    gPool2p45_pool45Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0428 : BasePool := (.leaf ⟨((-5215, -140, 2680), (-2380,
    -2465, -4760), (1240, -5320, 2135)), 4, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0429 : BasePool := (.leaf ⟨((4029, 522, 4230), (-3978,
    -1629, 3990), (1530, -5610, -765)), 0, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0430 : BasePool := (.node gPool2p45_pool45Part0428
    gPool2p45_pool45Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0431 : BasePool := (.leaf ⟨((4135, -4100, -700), (-3700,
    -3175, -3260), (1900, 2740, -4825)), 2, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0432 : BasePool := (.leaf ⟨((4385, 3880, -340), (3560,
    -3785, 2720), (1580, -2240, -5185)), 3, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0433 : BasePool := (.node gPool2p45_pool45Part0431
    gPool2p45_pool45Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0434 : BasePool := (.node gPool2p45_pool45Part0430
    gPool2p45_pool45Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0435 : BasePool := (.leaf ⟨((-2061, 5310, -1398), (-5490,
    -1965, 630), (102, 1530, 5661)), 0, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0436 : BasePool := (.leaf ⟨((4131, 2142, 3570), (4158,
    -1869, -3690), (-210, 5130, -2835)), 0, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0437 : BasePool := (.node gPool2p45_pool45Part0435
    gPool2p45_pool45Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0438 : BasePool := (.leaf ⟨((-2205, 3690, -3990), (-1926,
    -4557, -3150), (-5082, 126, 2925)), 0, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0439 : BasePool := (.leaf ⟨((2733, -5094, 990), (-4230,
    -2835, -2910), (3006, 642, -4995)), 0, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0440 : BasePool := (.node gPool2p45_pool45Part0438
    gPool2p45_pool45Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0441 : BasePool := (.node gPool2p45_pool45Part0437
    gPool2p45_pool45Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0442 : BasePool := (.node gPool2p45_pool45Part0434
    gPool2p45_pool45Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0443 : BasePool := (.node gPool2p45_pool45Part0427
    gPool2p45_pool45Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0444 : BasePool := (.node gPool2p45_pool45Part0412
    gPool2p45_pool45Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0445 : BasePool := (.leaf ⟨((3545, -340, -4660), (3140,
    4505, 2060), (3460,
    -3740, 2905)), 1, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0446 : BasePool := (.leaf ⟨((5185, 1460, -2320), (2380,
    65,
    5360), (1360, -5680,
    -535)), 4, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0447 : BasePool := (.node gPool2p45_pool45Part0445
    gPool2p45_pool45Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0448 : BasePool := (.leaf ⟨((-1059, 5670, -1062), (-1530,
    765, 5610), (5562, 1290,
    1341)), 0, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0449 : BasePool := (.leaf ⟨((-1341, 3330, -4638), (4770,
    -1965, -2790), (-3138, -4410,
    -2259)), 0, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0450 : BasePool := (.node gPool2p45_pool45Part0448
    gPool2p45_pool45Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0451 : BasePool := (.node gPool2p45_pool45Part0447
    gPool2p45_pool45Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0452 : BasePool := (.leaf ⟨((-5759, 388, -1040), (-220,
    -5785, -940),
    (-1088, -884, 5695)), 1, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0453 : BasePool := (.leaf ⟨((4375, -3200, -2240), (-128,
    -3479, 4720), (-3904,
    -3472, -2665)), 1, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0454 : BasePool := (.node gPool2p45_pool45Part0452
    gPool2p45_pool45Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0455 : BasePool := (.leaf ⟨((-1433, -1844, 5380), (556,
    -5567, -1760),
    (5660, 80, 1535)), 1, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0456 : BasePool := (.leaf ⟨((425, 2600, 5240), (-5848,
    311,
    320), (-136, -5248,
    2615)), 1, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0457 : BasePool := (.node gPool2p45_pool45Part0455
    gPool2p45_pool45Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0458 : BasePool := (.node gPool2p45_pool45Part0454
    gPool2p45_pool45Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0459 : BasePool := (.node gPool2p45_pool45Part0451
    gPool2p45_pool45Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0460 : BasePool := (.leaf ⟨((-3415, 4760, -280), (1064,
    425,
    -5752), (-4648, -3400, -1111)), 1, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0461 : BasePool := (.leaf ⟨((-4865, 2140, -2480), (2876,
    665,
    -5068), (-1568, -5420, -1601)), 1, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0462 : BasePool := (.node gPool2p45_pool45Part0460
    gPool2p45_pool45Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0463 : BasePool := (.leaf ⟨((1193, -2824, 5000), (5624,
    -457, -1600), (1160, 5120, 2615)), 1, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0464 : BasePool := (.leaf ⟨((5033, 2744, 1240), (-2056,
    1367,
    5320), (2200, -5000, 2135)), 2, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0465 : BasePool := (.node gPool2p45_pool45Part0463
    gPool2p45_pool45Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0466 : BasePool := (.node gPool2p45_pool45Part0462
    gPool2p45_pool45Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0467 : BasePool := (.leaf ⟨((4097, 2720, 3196),
    (3440, -4735, -380), (2404, 2140, -4903)), 2, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0468 : BasePool := (.leaf ⟨((4223, -2560, -3164),
    (1360, 5185, -2380), (3836, 980, 4327)), 2, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0469 : BasePool := (.node gPool2p45_pool45Part0467
    gPool2p45_pool45Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0470 : BasePool := (.leaf ⟨((4097, 3196, 2720),
    (2404, -4903, 2140), (3440, -380, -4735)), 3, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0471 : BasePool := (.leaf ⟨((5033, 1240, 2744), (-2200,
    -2135, 5000), (2056, -5320, -1367)), 3, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0472 : BasePool := (.node gPool2p45_pool45Part0470
    gPool2p45_pool45Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0473 : BasePool := (.node gPool2p45_pool45Part0469
    gPool2p45_pool45Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0474 : BasePool := (.node gPool2p45_pool45Part0466
    gPool2p45_pool45Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0475 : BasePool := (.node gPool2p45_pool45Part0459
    gPool2p45_pool45Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0476 : BasePool := (.leaf ⟨((3689, -4352, -1360), (-3200,
    -1225, -4760), (3248, 3736, -3145)), 3, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0477 : BasePool := (.leaf ⟨((-3391, 3712, -3020), (4720,
    1985, -2860), (-788, -4084, -4135)), 4, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0478 : BasePool := (.node gPool2p45_pool45Part0476
    gPool2p45_pool45Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0479 : BasePool := (.leaf ⟨((-3161, -1948, -4540), (4580,
    865, -3560), (1852, -5464, 1055)), 4, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0480 : BasePool := (.leaf ⟨((-3391, -3020, 3712), (-788,
    -4135, -4084), (4720, -2860, 1985)), 4, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0481 : BasePool := (.node gPool2p45_pool45Part0479
    gPool2p45_pool45Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0482 : BasePool := (.node gPool2p45_pool45Part0478
    gPool2p45_pool45Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0483 : BasePool := (.leaf ⟨((-3161, -4540, -1948), (1852,
    1055, -5464), (4580, -3560, 865)), 4, 2, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0484 : BasePool := (.leaf ⟨((-935, -5780, -340), (-4420,
    935, -3740), (3740, -340, -4505)), 2, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0485 : BasePool := (.node gPool2p45_pool45Part0483
    gPool2p45_pool45Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0486 : BasePool := (.leaf ⟨((3815, -3740, 2420), (-4444,
    -2975, 2408), (-308, -3400, -4769)), 3, 2, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0487 : BasePool := (.leaf ⟨((-4505, 340, 3740), (3740,
    935,
    4420), (-340, 5780, -935)), 2, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0488 : BasePool := (.node gPool2p45_pool45Part0486
    gPool2p45_pool45Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0489 : BasePool := (.node gPool2p45_pool45Part0485
    gPool2p45_pool45Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0490 : BasePool := (.node gPool2p45_pool45Part0482
    gPool2p45_pool45Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0491 : BasePool := (.leaf ⟨((2975, 4760, -1700), (-952,
    2465, 5236), (4964, -2380, 2023)),
    2, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0492 : BasePool := (.leaf ⟨((-2431, 3808, 3740), (2992,
    -2431, 4420), (4420, 3740, -935)), 3, 4, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0493 : BasePool := (.node gPool2p45_pool45Part0491
    gPool2p45_pool45Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0494 : BasePool := (.leaf ⟨((5215, -2380, 1240), (-140,
    2465, 5320), (-2680, -4760, 2135)), 3, 0, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0495 : BasePool := (.leaf ⟨((-4097, -896, -4100), (1904,
    -5503, -700), (-3740, -1820, 4135)), 1, 1, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0496 : BasePool := (.node gPool2p45_pool45Part0494
    gPool2p45_pool45Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0497 : BasePool := (.node gPool2p45_pool45Part0493
    gPool2p45_pool45Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0498 : BasePool := (.leaf ⟨((3553, -1496, 4420), (-1496,
    4897, 2860), (-4420, -2860, 2585)),
    1, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0499 : BasePool := (.leaf ⟨((3553, 4420, -1496), (4420,
    -2585, 2860), (1496, -2860, -4897)), 1, 2,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0500 : BasePool := (.node gPool2p45_pool45Part0498
    gPool2p45_pool45Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0501 : BasePool := (.leaf ⟨((5023, -2936, 740), (-536,
    -2273, -5380), (2980, 4540, -2215)), 2, 1,
    16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0502 : BasePool := (.leaf ⟨((2329, -2828, 4580), (2380,
    -3935, -3640), (4828, 3304, -415)), 2, 1, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0503 : BasePool := (.node gPool2p45_pool45Part0501
    gPool2p45_pool45Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0504 : BasePool := (.node gPool2p45_pool45Part0500
    gPool2p45_pool45Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0505 : BasePool := (.node gPool2p45_pool45Part0497
    gPool2p45_pool45Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0506 : BasePool := (.node gPool2p45_pool45Part0490
    gPool2p45_pool45Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0507 : BasePool := (.node gPool2p45_pool45Part0475
    gPool2p45_pool45Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0508 : BasePool := (.node gPool2p45_pool45Part0444
    gPool2p45_pool45Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0509 : BasePool := (.node gPool2p45_pool45Part0381
    gPool2p45_pool45Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p45_pool45Part0510 : BasePool := (.node gPool2p45_pool45Part0254
    gPool2p45_pool45Part0509)

/-- Generated certificate root. -/
noncomputable def pool45 : BasePool := gPool2p45_pool45Part0510

theorem pool45_ok : poolValid 17 23 dirs17 dirs23 pool45 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
