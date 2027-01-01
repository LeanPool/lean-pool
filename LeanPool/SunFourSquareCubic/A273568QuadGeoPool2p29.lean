/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p29 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool29` for the quad geo pool2p29 case. -/
noncomputable abbrev gPool2p29_pool29Part0000 : BasePool := (.leaf ⟨((-425, 3400, 4760), (2632,
    -4151, 3200), (5224, 2368, -1225)), 2, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0001 : BasePool := (.leaf ⟨((765, 3570, -4590), (2370,
    -4419,
    -3042), (-5310, -1458, -2019)), 0, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0002 : BasePool := (.node gPool2p29_pool29Part0000
    gPool2p29_pool29Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0003 : BasePool := (.leaf ⟨((5085, 2790, 870), (-1530,
    4029,
    -3978), (-2490, 3222, 4221)), 0, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0004 : BasePool := (.leaf ⟨((4275, 2754, -2922), (3150,
    -4947, -54),
    (-2490, -1530, -5085)), 0, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0005 : BasePool := (.node gPool2p29_pool29Part0003
    gPool2p29_pool29Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0006 : BasePool := (.node gPool2p29_pool29Part0002
    gPool2p29_pool29Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0007 : BasePool := (.leaf ⟨((3689, -1360, 4352), (-3248,
    3145, 3736), (-3200, -4760, 1225)), 1, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0008 : BasePool := (.leaf ⟨((-5119, -2608, -1180), (2720,
    -5185, -340), (-892, -844, 5735)), 1, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0009 : BasePool := (.node gPool2p29_pool29Part0007
    gPool2p29_pool29Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0010 : BasePool := (.leaf ⟨((4249, -3668, 1700), (-940,
    -3295, -4760), (3932, 3176, -2975)), 2, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0011 : BasePool := (.leaf ⟨((4375, -3200, 2240), (-128,
    -3479,
    -4720), (3904, 3472, -2665)), 2, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0012 : BasePool := (.node gPool2p29_pool29Part0010
    gPool2p29_pool29Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0013 : BasePool := (.node gPool2p29_pool29Part0009
    gPool2p29_pool29Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0014 : BasePool := (.node gPool2p29_pool29Part0006
    gPool2p29_pool29Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0015 : BasePool := (.leaf ⟨((-2401, -3400,
    4132), (-5032, 2975, -476), (-1820, -3740, -4135)), 2, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0016 : BasePool := (.leaf ⟨((1825, 5548, 536),
    (-1900, 89, 5548), (5240, -1900, 1825)), 2, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0017 : BasePool := (.node gPool2p29_pool29Part0015
    gPool2p29_pool29Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0018 : BasePool := (.leaf ⟨((2201, 1060, -5332),
    (-4868, 2945, -1424), (2420, 4960, 1985)), 3, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0019 : BasePool := (.leaf ⟨((4897, -2860, -1496), (2860,
    2585, 4420), (-1496, -4420, 3553)), 3, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0020 : BasePool := (.node gPool2p29_pool29Part0018
    gPool2p29_pool29Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0021 : BasePool := (.node gPool2p29_pool29Part0017
    gPool2p29_pool29Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0022 : BasePool := (.leaf ⟨((-919, 2992,
    -4960), (80, -5015, -3040), (-5792, -544, 745)), 3, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0023 : BasePool := (.leaf ⟨((-115, -1150, -5750),
    (3910, -4301, 782), (-4370, -3818, 851)), 2, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0024 : BasePool := (.node gPool2p29_pool29Part0022
    gPool2p29_pool29Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0025 : BasePool := (.leaf ⟨((-851, 782, -5750),
    (3818, -4301, -1150), (-4370, -3910, 115)), 3, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0026 : BasePool := (.leaf ⟨((-765, -3990, 4230), (5610,
    -1629, -522), (1530, 3978, 4029)), 0, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0027 : BasePool := (.node gPool2p29_pool29Part0025
    gPool2p29_pool29Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0028 : BasePool := (.node gPool2p29_pool29Part0024
    gPool2p29_pool29Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0029 : BasePool := (.node gPool2p29_pool29Part0021
    gPool2p29_pool29Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0030 : BasePool := (.node gPool2p29_pool29Part0014
    gPool2p29_pool29Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0031 : BasePool := (.leaf ⟨((765, 5406, -2142), (-2370,
    -1683, -5094), (-5310, 1530, 1965)), 0, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0032 : BasePool := (.leaf ⟨((2355, -3762, 3834), (4590,
    -765, -3570), (2790, 4434, 2637)), 0, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0033 : BasePool := (.node gPool2p29_pool29Part0031
    gPool2p29_pool29Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0034 : BasePool := (.leaf ⟨((4415, -2380, 3040), (532,
    -4199, -4060), (3824, 3332, -2945)), 2, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0035 : BasePool := (.leaf ⟨((-1063, 980, -5684), (980,
    -5665, -1160), (-5684, -1160, 863)), 2, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0036 : BasePool := (.node gPool2p29_pool29Part0034
    gPool2p29_pool29Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0037 : BasePool := (.node gPool2p29_pool29Part0033
    gPool2p29_pool29Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0038 : BasePool := (.leaf ⟨((-4865, -3268, -224), (-2980,
    4249, 2732), (-1360, 2380, -5185)), 3, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0039 : BasePool := (.leaf ⟨((-935, 1220, -5660), (4420,
    -3553, -1496), (-3740, -4504, -353)), 3, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0040 : BasePool := (.node gPool2p29_pool29Part0038
    gPool2p29_pool29Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0041 : BasePool := (.leaf ⟨((-5015, 2720, 1360), (1888,
    4841, -2720), (-2384, -1888, -5015)), 3, 4, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0042 : BasePool := (.leaf ⟨((3007, 5024, 340), (976,
    -193,
    -5780), (-4940, 3020, -935)), 3, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0043 : BasePool := (.node gPool2p29_pool29Part0041
    gPool2p29_pool29Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0044 : BasePool := (.node gPool2p29_pool29Part0040
    gPool2p29_pool29Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0045 : BasePool := (.node gPool2p29_pool29Part0037
    gPool2p29_pool29Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0046 : BasePool := (.leaf ⟨((3295, 4076, 2632), (-940,
    -2585, 5180), (4760, -3332, -799)),
    3, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0047 : BasePool := (.leaf ⟨((-2355, -4590, 2790), (-810,
    3315, 4770), (-5310, 1530, -1965)), 0, 0,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0048 : BasePool := (.node gPool2p29_pool29Part0046
    gPool2p29_pool29Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0049 : BasePool := (.leaf ⟨((-935, -5780, 340), (5660,
    -985,
    -1180), (1220, 140, 5735)), 1, 0,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0050 : BasePool := (.leaf ⟨((-3645, -210, -4590), (1614,
    5427, -1530), (4302, -2214, -3315)), 0, 1, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0051 : BasePool := (.node gPool2p29_pool29Part0049
    gPool2p29_pool29Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0052 : BasePool := (.node gPool2p29_pool29Part0048
    gPool2p29_pool29Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0053 : BasePool := (.leaf ⟨((4351, 2368, -3140), (-80,
    4735,
    3460), (3932, -2524, 3545)), 1,
    1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0054 : BasePool := (.leaf ⟨((857, -1276, 5660), (-1724,
    5407, 1480), (-5540, -1880, 415)), 1, 4, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0055 : BasePool := (.node gPool2p29_pool29Part0053
    gPool2p29_pool29Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0056 : BasePool := (.leaf ⟨((-2023, -2380, -4964),
    (-3820,
    4415, -560), (3964, 3040, -3073)), 2, 2,
    14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0057 : BasePool := (.leaf ⟨((2585, 5252, 364), (-1820,
    511,
    5552), (4940, -2560, 1855)), 2, 6, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0058 : BasePool := (.node gPool2p29_pool29Part0056
    gPool2p29_pool29Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0059 : BasePool := (.node gPool2p29_pool29Part0055
    gPool2p29_pool29Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0060 : BasePool := (.node gPool2p29_pool29Part0052
    gPool2p29_pool29Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0061 : BasePool := (.node gPool2p29_pool29Part0045
    gPool2p29_pool29Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0062 : BasePool := (.node gPool2p29_pool29Part0030
    gPool2p29_pool29Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0063 : BasePool := (.leaf ⟨((-863, -4120, 4084), (-4280,
    -2335,
    -3260), (3916, -3460, -2663)), 3, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0064 : BasePool := (.leaf ⟨((-935, 5660, -1220), (-3196,
    -1535,
    -4672), (-4828, -80, 3329)), 3, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0065 : BasePool := (.node gPool2p29_pool29Part0063
    gPool2p29_pool29Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0066 : BasePool := (.leaf ⟨((-4865, -2980, 1360), (3268,
    -4249, 2380), (-224, 2732, 5185)), 3, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0067 : BasePool := (.leaf ⟨((4865, -1360, -2980), (-2480,
    -5015,
    -1760), (-2140, 2720, -4735)), 1, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0068 : BasePool := (.node gPool2p29_pool29Part0066
    gPool2p29_pool29Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0069 : BasePool := (.node gPool2p29_pool29Part0065
    gPool2p29_pool29Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0070 : BasePool := (.leaf ⟨((-95, 4660, -3560),
    (-4940, 1855, 2560), (3160, 3040, 3895)), 1, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0071 : BasePool := (.leaf ⟨((-5427, -2214, -210), (-1530,
    3315, 4590), (-1614, 4302, -3645)), 0, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0072 : BasePool := (.node gPool2p29_pool29Part0070
    gPool2p29_pool29Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0073 : BasePool := (.leaf ⟨((3383, 3944, 2720),
    (-4456, 1367, 3560), (1760, -4120, 3785)), 1, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0074 : BasePool := (.leaf ⟨((5863, 100, -116), (-100,
    -865, -5800), (-116, 5800, -863)), 1, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0075 : BasePool := (.node gPool2p29_pool29Part0073
    gPool2p29_pool29Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0076 : BasePool := (.node gPool2p29_pool29Part0072
    gPool2p29_pool29Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0077 : BasePool := (.node gPool2p29_pool29Part0069
    gPool2p29_pool29Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0078 : BasePool := (.leaf ⟨((1855,
    4660, 3040), (-916, -2905, 5012), (5488, -2060, -191)), 1, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0079 : BasePool := (.leaf ⟨((-2401, -4132,
    -3400), (1820, -4135, 3740), (-5032, 476, 2975)), 1, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0080 : BasePool := (.node gPool2p29_pool29Part0078
    gPool2p29_pool29Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0081 : BasePool := (.leaf ⟨((-5449,
    -2032, 760), (-80, -1865, -5560), (2168, -5176, 1705)), 2, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0082 : BasePool := (.leaf ⟨((-5705, 1240,
    560), (296, -1225, 5728), (1328, 5600, 1129)), 2, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0083 : BasePool := (.node gPool2p29_pool29Part0081
    gPool2p29_pool29Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0084 : BasePool := (.node gPool2p29_pool29Part0080
    gPool2p29_pool29Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0085 : BasePool := (.leaf ⟨((289,
    340, -5848), (5548, -1895, 164), (-1880, -5540, -415)), 2, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0086 : BasePool := (.leaf ⟨((193, -3020,
    5024), (5780, 935, 340), (-976, 4940, 3007)), 2, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0087 : BasePool := (.node gPool2p29_pool29Part0085
    gPool2p29_pool29Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0088 : BasePool := (.leaf ⟨((2585, 4940,
    -1820), (-4940, 2977, 1064), (1820, 1064, 5473)), 2, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0089 : BasePool := (.leaf ⟨((-1865, -80, 5560),
    (-5360, -1535, -1820), (1480, -5660, 415)), 1, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0090 : BasePool := (.node gPool2p29_pool29Part0088
    gPool2p29_pool29Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0091 : BasePool := (.node gPool2p29_pool29Part0087
    gPool2p29_pool29Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0092 : BasePool := (.node gPool2p29_pool29Part0084
    gPool2p29_pool29Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0093 : BasePool := (.node gPool2p29_pool29Part0077
    gPool2p29_pool29Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0094 : BasePool := (.leaf ⟨((2349, 2910, -4518), (5070,
    -2835, 810), (-1782, -4230, -3651)), 0, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0095 : BasePool := (.leaf ⟨((-675, 5598, -1614), (-5490,
    -1155, -1710), (-1950, 1314, 5373)), 0, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0096 : BasePool := (.node gPool2p29_pool29Part0094
    gPool2p29_pool29Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0097 : BasePool := (.leaf ⟨((1151, -2032, 5380), (-4000,
    -4225, -740), (4132, -3524, -2215)), 2, 1, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0098 : BasePool := (.leaf ⟨((-5225, -2000, 1760), (-2608,
    4631, -2480), (-544, -2992, -5015)), 2, 1, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0099 : BasePool := (.node gPool2p29_pool29Part0097
    gPool2p29_pool29Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0100 : BasePool := (.node gPool2p29_pool29Part0096
    gPool2p29_pool29Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0101 : BasePool := (.leaf ⟨((1097, -4720, 3304), (4720,
    2665, 2240), (-3304, 2240, 4297)),
    2, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0102 : BasePool := (.leaf ⟨((2377, 1136, -5240), (-1936,
    5527, 320), (5000, 1600, 2615)), 3, 1, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0103 : BasePool := (.node gPool2p29_pool29Part0101
    gPool2p29_pool29Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0104 : BasePool := (.leaf ⟨((4385, 3880, -340), (-3400,
    4063, 2516), (1900, -1684, 5287)), 3, 6, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0105 : BasePool := (.leaf ⟨((-2461, -5198, -1150), (598,
    989, -5750), (5290, -2530, 115)), 3, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0106 : BasePool := (.node gPool2p29_pool29Part0104
    gPool2p29_pool29Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0107 : BasePool := (.node gPool2p29_pool29Part0103
    gPool2p29_pool29Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0108 : BasePool := (.node gPool2p29_pool29Part0100
    gPool2p29_pool29Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0109 : BasePool := (.leaf ⟨((-1485, -210, 5670), (4410,
    3645, 1290), (-3570, 4590, -765)),
    0, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0110 : BasePool := (.leaf ⟨((3391, -788, 4720), (-3020,
    4135, 2860), (-3712, -4084, 1985)), 1, 4,
    5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0111 : BasePool := (.node gPool2p29_pool29Part0109
    gPool2p29_pool29Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0112 : BasePool := (.leaf ⟨((-3815, 4180, -1540), (-4268,
    -2849, 2840), (1276, 2968, 4895)), 2,
    1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0113 : BasePool := (.leaf ⟨((2019, -1458, 5310), (-3042,
    4419, 2370), (-4590, -3570, 765)), 0, 1, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0114 : BasePool := (.node gPool2p29_pool29Part0112
    gPool2p29_pool29Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0115 : BasePool := (.node gPool2p29_pool29Part0111
    gPool2p29_pool29Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0116 : BasePool := (.leaf ⟨((5085, -2490, -1530), (2922,
    4275, 2754), (-54, -3150, 4947)), 0,
    3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0117 : BasePool := (.leaf ⟨((-5633, -740, -1456), (1540,
    -665, -5620), (544, -5780, 833)), 2, 3, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0118 : BasePool := (.node gPool2p29_pool29Part0116
    gPool2p29_pool29Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0119 : BasePool := (.leaf ⟨((5479, -1580, -1372), (-1972,
    -5185, -1904), (-700, 2240, -5375)), 2, 3,
    15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0120 : BasePool := (.leaf ⟨((425, -3400, -4760), (5576,
    -1207, 1360), (-1768, -4624, 3145)), 2, 1, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0121 : BasePool := (.node gPool2p29_pool29Part0119
    gPool2p29_pool29Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0122 : BasePool := (.node gPool2p29_pool29Part0118
    gPool2p29_pool29Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0123 : BasePool := (.node gPool2p29_pool29Part0115
    gPool2p29_pool29Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0124 : BasePool := (.node gPool2p29_pool29Part0108
    gPool2p29_pool29Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0125 : BasePool := (.node gPool2p29_pool29Part0093
    gPool2p29_pool29Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0126 : BasePool := (.node gPool2p29_pool29Part0062
    gPool2p29_pool29Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0127 : BasePool := (.leaf ⟨((-1955, -5474, 782), (-5290,
    2093, 1426), (-1610, -230, -5635)), 2, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0128 : BasePool := (.leaf ⟨((-4531, -1150, -3542),
    (-1610,
    5635,
    230), (3358, 1150, -4669)), 2, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0129 : BasePool := (.node gPool2p29_pool29Part0127
    gPool2p29_pool29Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0130 : BasePool := (.leaf ⟨((3553, 1496, 4420), (-3400,
    -2975,
    3740), (3196, -4828, -935)), 3, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0131 : BasePool := (.leaf ⟨((-2975, 1240, 4900), (4760,
    -1225, 3200),
    (1700, 5600, -385)), 1, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0132 : BasePool := (.node gPool2p29_pool29Part0130
    gPool2p29_pool29Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0133 : BasePool := (.node gPool2p29_pool29Part0129
    gPool2p29_pool29Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0134 : BasePool := (.leaf ⟨((1255, -5540, 1460), (-4340,
    -1895, -3460), (3740, -340, -4505)), 2, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0135 : BasePool := (.leaf ⟨((5715, 270, -1290), (-1314,
    723,
    -5670), (-102, 5814, 765)), 0, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0136 : BasePool := (.node gPool2p29_pool29Part0134
    gPool2p29_pool29Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0137 : BasePool := (.leaf ⟨((45, -2490, -5310), (-3462,
    4275,
    -2034), (4734, 3150, -1437)), 0, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0138 : BasePool := (.leaf ⟨((-1533, 2394, 5130), (5130,
    2835, 210),
    (-2394, 4542, -2835)), 0, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0139 : BasePool := (.node gPool2p29_pool29Part0137
    gPool2p29_pool29Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0140 : BasePool := (.node gPool2p29_pool29Part0136
    gPool2p29_pool29Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0141 : BasePool := (.node gPool2p29_pool29Part0133
    gPool2p29_pool29Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0142 : BasePool := (.leaf ⟨((-765, 990, 5730),
    (-4590, -3651, 18), (3570, -4482, 1251)), 0, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0143 : BasePool := (.leaf ⟨((-2215, 740, -5380), (5420,
    665, -2140), (340, -5780, -935)), 1, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0144 : BasePool := (.node gPool2p29_pool29Part0142
    gPool2p29_pool29Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0145 : BasePool := (.leaf ⟨((-2615, 1720, 4960), (1160,
    -5215, 2420), (5120, 2060, 1985)), 1, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0146 : BasePool := (.leaf ⟨((2975, 3740, -3400), (-3740,
    -1025,
    -4400), (-3400, 4400, 1865)), 1, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0147 : BasePool := (.node gPool2p29_pool29Part0145
    gPool2p29_pool29Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0148 : BasePool := (.node gPool2p29_pool29Part0144
    gPool2p29_pool29Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0149 : BasePool := (.leaf ⟨((-5661, -1398, -630),
    (102, 2061, -5490), (1530, -5310, -1965)), 0, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0150 : BasePool := (.leaf ⟨((-3789, 2370, 3798), (2910,
    5085, -270), (-3402, 1710, -4461)), 0, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0151 : BasePool := (.node gPool2p29_pool29Part0149
    gPool2p29_pool29Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0152 : BasePool := (.leaf ⟨((-573, -5670, 1386), (1386,
    -1485, -5502), (5670, -210, 1485)), 0, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0153 : BasePool := (.leaf ⟨((-1827, 810, 5514), (-4986,
    2355,
    -1998), (-2490, -5310, -45)), 0, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0154 : BasePool := (.node gPool2p29_pool29Part0152
    gPool2p29_pool29Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0155 : BasePool := (.node gPool2p29_pool29Part0151
    gPool2p29_pool29Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0156 : BasePool := (.node gPool2p29_pool29Part0148
    gPool2p29_pool29Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0157 : BasePool := (.node gPool2p29_pool29Part0141
    gPool2p29_pool29Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0158 : BasePool := (.leaf ⟨((-2733,
    -4230, 3006), (-5094, 2835, -642), (-990, -2910, -4995)), 0, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0159 : BasePool := (.leaf ⟨((675, 3510,
    -4650), (3222, -4125, -2646), (-4854, -2250, -2403)), 0, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0160 : BasePool := (.node gPool2p29_pool29Part0158
    gPool2p29_pool29Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0161 : BasePool := (.leaf ⟨((2019,
    5310, 1458), (-4590, 765, 3570), (3042, -2370, 4419)), 0, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0162 : BasePool := (.leaf ⟨((-4275, -450,
    3990), (-4014, 627, -4230), (-102, -5814, -765)), 0, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0163 : BasePool := (.node gPool2p29_pool29Part0161
    gPool2p29_pool29Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0164 : BasePool := (.node gPool2p29_pool29Part0160
    gPool2p29_pool29Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0165 : BasePool := (.leaf ⟨((-4199, 532, 4060), (-2380,
    4415, -3040), (-3332, -3824, -2945)), 1, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0166 : BasePool := (.leaf ⟨((1921, -128, -5540), (-1360,
    -5695, -340), (-5372, 1396, -1895)), 1, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0167 : BasePool := (.node gPool2p29_pool29Part0165
    gPool2p29_pool29Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0168 : BasePool := (.leaf ⟨((3895, -704, -4328), (2560,
    5065, 1480), (3560, -2872, 3671)), 1, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0169 : BasePool := (.leaf ⟨((1705, 2728, -4904), (4840,
    1879, 2728), (2840, -4840, -1705)), 1, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0170 : BasePool := (.node gPool2p29_pool29Part0168
    gPool2p29_pool29Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0171 : BasePool := (.node gPool2p29_pool29Part0167
    gPool2p29_pool29Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0172 : BasePool := (.node gPool2p29_pool29Part0164
    gPool2p29_pool29Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0173 : BasePool := (.leaf ⟨((3383, 3944, -2720), (-4456,
    1367, -3560), (-1760, 4120, 3785)), 2, 1,
    7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0174 : BasePool := (.leaf ⟨((863, -5800, -116), (5800,
    865,
    -100), (116, -100, 5863)), 2, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0175 : BasePool := (.node gPool2p29_pool29Part0173
    gPool2p29_pool29Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0176 : BasePool := (.leaf ⟨((-1705, -5560, 760), (5176,
    -1865, -2032), (2168, 80, 5449)), 2, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0177 : BasePool := (.leaf ⟨((4735, -80, -3460), (1760,
    -4993, 2524), (-2980, -3076, -4007)), 2, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0178 : BasePool := (.node gPool2p29_pool29Part0176
    gPool2p29_pool29Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0179 : BasePool := (.node gPool2p29_pool29Part0175
    gPool2p29_pool29Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0180 : BasePool := (.leaf ⟨((-65, 2860, 5120), (1460,
    4967,
    -2756), (-5680, 1244, -767)), 2, 6, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0181 : BasePool := (.leaf ⟨((-5441, -2188, -80), (-1900,
    4825, -2740), (1088, -2516, -5185)), 3, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0182 : BasePool := (.node gPool2p29_pool29Part0180
    gPool2p29_pool29Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0183 : BasePool := (.leaf ⟨((-1193, 5624, -1160), (2824,
    -457, -5120), (-5000, -1600, -2615)), 3, 4, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0184 : BasePool := (.leaf ⟨((1025, 5632, -1276), (4400,
    -1601, -3532), (-3740, -340, -4505)), 3, 6, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0185 : BasePool := (.node gPool2p29_pool29Part0183
    gPool2p29_pool29Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0186 : BasePool := (.node gPool2p29_pool29Part0182
    gPool2p29_pool29Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0187 : BasePool := (.node gPool2p29_pool29Part0179
    gPool2p29_pool29Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0188 : BasePool := (.node gPool2p29_pool29Part0172
    gPool2p29_pool29Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0189 : BasePool := (.node gPool2p29_pool29Part0157
    gPool2p29_pool29Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0190 : BasePool := (.leaf ⟨((1683, -1530, -5406), (5610,
    765, 1530),
    (306, -5610, 1683)), 0, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0191 : BasePool := (.leaf ⟨((-833, 544, -5780), (-1360,
    -5695, -340), (-5644,
    1292, 935)), 1, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0192 : BasePool := (.node gPool2p29_pool29Part0190
    gPool2p29_pool29Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0193 : BasePool := (.leaf ⟨((-1225, 3200, 4760), (5600,
    -385, 1700), (1240,
    4900, -2975)), 1, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0194 : BasePool := (.leaf ⟨((-2585, 3580, -3860), (4340,
    -985, -3820), (-2980,
    -4540, -2215)), 1, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0195 : BasePool := (.node gPool2p29_pool29Part0193
    gPool2p29_pool29Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0196 : BasePool := (.node gPool2p29_pool29Part0192
    gPool2p29_pool29Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0197 : BasePool := (.leaf ⟨((3425, -100, 4760), (-4700,
    865,
    3400),
    (-760, -5800, 425)), 1, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0198 : BasePool := (.leaf ⟨((4825, 1900, -2740), (-700,
    -4135, -4100), (-3260,
    3700, -3175)), 2, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0199 : BasePool := (.node gPool2p29_pool29Part0197
    gPool2p29_pool29Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0200 : BasePool := (.leaf ⟨((-5185, -1580, 2240), (340,
    4385, 3880), (-2720,
    3560, -3785)), 3, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0201 : BasePool := (.leaf ⟨((1683, -1530, 5406), (5094,
    -1965, -2142), (2370, 5310,
    765)), 0, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0202 : BasePool := (.node gPool2p29_pool29Part0200
    gPool2p29_pool29Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0203 : BasePool := (.node gPool2p29_pool29Part0199
    gPool2p29_pool29Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0204 : BasePool := (.node gPool2p29_pool29Part0196
    gPool2p29_pool29Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0205 : BasePool := (.leaf ⟨((-5633, 544, 1540), (-1456,
    833,
    -5620),
    (-740, -5780, -665)), 1, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0206 : BasePool := (.leaf ⟨((-1921, -1360, 5372), (4672,
    -3455, 796), (2980,
    4540, 2215)), 1, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0207 : BasePool := (.node gPool2p29_pool29Part0205
    gPool2p29_pool29Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0208 : BasePool := (.leaf ⟨((-115, 3910, 4370), (5290,
    1955,
    -1610), (-2530,
    3910, -3565)), 3, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0209 : BasePool := (.leaf ⟨((765, -1530, 5610), (-5610,
    -1683, 306), (1530, -5406,
    -1683)), 0, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0210 : BasePool := (.node gPool2p29_pool29Part0208
    gPool2p29_pool29Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0211 : BasePool := (.node gPool2p29_pool29Part0207
    gPool2p29_pool29Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0212 : BasePool := (.leaf ⟨((765, 1530, -5610), (5610,
    -1683, 306), (-1530,
    -5406, -1683)), 0, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0213 : BasePool := (.leaf ⟨((2975, -3400, -3740), (-4760,
    -425, -3400), (1700, 4760,
    -2975)), 2, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0214 : BasePool := (.node gPool2p29_pool29Part0212
    gPool2p29_pool29Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0215 : BasePool := (.leaf ⟨((-115, -1150, 5750), (3910,
    -4301, -782), (4370, 3818,
    851)), 1, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0216 : BasePool := (.leaf ⟨((4301, 3910, 782), (2530,
    -3565,
    3910), (3082, -2530, -4301)), 3,
    3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0217 : BasePool := (.node gPool2p29_pool29Part0215
    gPool2p29_pool29Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0218 : BasePool := (.node gPool2p29_pool29Part0214
    gPool2p29_pool29Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0219 : BasePool := (.node gPool2p29_pool29Part0211
    gPool2p29_pool29Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0220 : BasePool := (.node gPool2p29_pool29Part0204
    gPool2p29_pool29Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0221 : BasePool := (.leaf ⟨((989, 598, 5750), (-5198,
    -2461,
    1150),
    (2530, -5290, 115)), 3, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0222 : BasePool := (.leaf ⟨((115, 506, -5842), (-2530,
    -5267, -506), (-5290,
    2530, 115)), 4, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0223 : BasePool := (.node gPool2p29_pool29Part0221
    gPool2p29_pool29Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0224 : BasePool := (.leaf ⟨((-1955, -782, 5474), (-5290,
    1955, -1610), (-1610,
    -5474, -1357)), 2, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0225 : BasePool := (.leaf ⟨((-1955, 4462, 3266), (3910,
    3565, -2530), (-3910, 1334,
    -4163)), 2, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0226 : BasePool := (.node gPool2p29_pool29Part0224
    gPool2p29_pool29Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0227 : BasePool := (.node gPool2p29_pool29Part0223
    gPool2p29_pool29Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0228 : BasePool := (.leaf ⟨((935, -3740, -4420), (-4420,
    2431, -2992),
    (3740, 3808, -2431)), 3, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0229 : BasePool := (.leaf ⟨((-2975, -476, 5032), (1700,
    -5593, 476), (4760,
    1700, 2975)), 1, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0230 : BasePool := (.node gPool2p29_pool29Part0228
    gPool2p29_pool29Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0231 : BasePool := (.leaf ⟨((-935, -340, -5780), (-5780,
    -289, 952), (-340,
    5848, -289)), 3, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0232 : BasePool := (.leaf ⟨((-5287, -884, -2380), (-340,
    5695, -1360), (2516, -1088,
    -5185)), 3, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0233 : BasePool := (.node gPool2p29_pool29Part0231
    gPool2p29_pool29Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0234 : BasePool := (.node gPool2p29_pool29Part0230
    gPool2p29_pool29Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0235 : BasePool := (.node gPool2p29_pool29Part0227
    gPool2p29_pool29Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0236 : BasePool := (.leaf ⟨((765, 3570, -4590), (4230,
    2835,
    2910), (3990, -3690, -2205)), 0, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0237 : BasePool := (.leaf ⟨((5695, 340, 1360), (884,
    -5287,
    -2380),
    (1088, 2516, -5185)), 1, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0238 : BasePool := (.node gPool2p29_pool29Part0236
    gPool2p29_pool29Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0239 : BasePool := (.leaf ⟨((2975, -2788, -4216), (-3740,
    -4505, 340),
    (-3400, 2516, -4063)), 1, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0240 : BasePool := (.leaf ⟨((-4515, -3330, -1710), (630,
    1965, -5490),
    (3690, -4410, -1155)), 0, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0241 : BasePool := (.node gPool2p29_pool29Part0239
    gPool2p29_pool29Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0242 : BasePool := (.node gPool2p29_pool29Part0238
    gPool2p29_pool29Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0243 : BasePool := (.leaf ⟨((-3315, -4590, -1530), (810,
    -2355, 5310), (-4770, 2790, 1965)), 0, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0244 : BasePool := (.leaf ⟨((5325, 2250, 990), (-990,
    4125,
    -4050), (-2250, 3510, 4125)), 0, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0245 : BasePool := (.node gPool2p29_pool29Part0243
    gPool2p29_pool29Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0246 : BasePool := (.leaf ⟨((-765, 1530, 5610), (2370,
    -5085,
    1710), (5310, 2490, 45)), 0, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0247 : BasePool := (.leaf ⟨((765, 1290, -5670), (4590,
    -3645, -210),
    (-3570, -4410, -1485)), 0, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0248 : BasePool := (.node gPool2p29_pool29Part0246
    gPool2p29_pool29Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0249 : BasePool := (.node gPool2p29_pool29Part0245
    gPool2p29_pool29Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0250 : BasePool := (.node gPool2p29_pool29Part0242
    gPool2p29_pool29Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0251 : BasePool := (.node gPool2p29_pool29Part0235
    gPool2p29_pool29Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0252 : BasePool := (.node gPool2p29_pool29Part0220
    gPool2p29_pool29Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0253 : BasePool := (.node gPool2p29_pool29Part0189
    gPool2p29_pool29Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0254 : BasePool := (.node gPool2p29_pool29Part0126
    gPool2p29_pool29Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0255 : BasePool := (.leaf ⟨((1485, 3570, 4410), (-5670,
    765,
    1290), (210, -4590, 3645)), 0, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0256 : BasePool := (.leaf ⟨((5715, -990, 870), (1290,
    4995,
    -2790), (-270, 2910, 5085)), 0, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0257 : BasePool := (.node gPool2p29_pool29Part0255
    gPool2p29_pool29Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0258 : BasePool := (.leaf ⟨((765, -1290, 5670), (-4590,
    -3645, -210), (3570, -4410, -1485)), 0, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0259 : BasePool := (.leaf ⟨((-535, -5680, -1360), (5360,
    65,
    -2380), (2320, -1460, 5185)), 1, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0260 : BasePool := (.node gPool2p29_pool29Part0258
    gPool2p29_pool29Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0261 : BasePool := (.node gPool2p29_pool29Part0257
    gPool2p29_pool29Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0262 : BasePool := (.leaf ⟨((2335, -3260, -4280), (-1220,
    -4865, 3040), (-5240, -320, -2615)), 1, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0263 : BasePool := (.leaf ⟨((665, -2140, 5420), (-5780,
    -935, 340), (740, -5380, -2215)), 1, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0264 : BasePool := (.node gPool2p29_pool29Part0262
    gPool2p29_pool29Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0265 : BasePool := (.leaf ⟨((-1985, 2860, 4720), (5420,
    65,
    2240), (1040, 5120, -2665)), 1, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0266 : BasePool := (.leaf ⟨((2135, 1240, -5320), (2680,
    -5215, -140), (-4760, -2380, -2465)), 3, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0267 : BasePool := (.node gPool2p29_pool29Part0265
    gPool2p29_pool29Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0268 : BasePool := (.node gPool2p29_pool29Part0264
    gPool2p29_pool29Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0269 : BasePool := (.node gPool2p29_pool29Part0261
    gPool2p29_pool29Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0270 : BasePool := (.leaf ⟨((935, 4420, 3740), (-4940,
    2585,
    -1820), (-3020, -2860, 4135)), 3, 0,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0271 : BasePool := (.leaf ⟨((4865, 2140, 2480), (2980,
    -4735, -1760), (1360, 2720, -5015)), 3, 0, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0272 : BasePool := (.node gPool2p29_pool29Part0270
    gPool2p29_pool29Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0273 : BasePool := (.leaf ⟨((-2135, 5000, 2200), (2200,
    -1375, 5260), (5000, 2740, -1375)), 3, 0, 9,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0274 : BasePool := (.leaf ⟨((-4415, 80, -3860), (-560,
    -5815, 520), (-3820, 760, 4385)), 3, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0275 : BasePool := (.node gPool2p29_pool29Part0273
    gPool2p29_pool29Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0276 : BasePool := (.node gPool2p29_pool29Part0272
    gPool2p29_pool29Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0277 : BasePool := (.leaf ⟨((-765, 5610, 1530), (3990,
    1629,
    -3978), (-4230, 522, -4029)), 0, 5, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0278 : BasePool := (.leaf ⟨((-2835, -3690, -3570), (5130,
    -1869, -2142), (210, -4158, 4131)), 0, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0279 : BasePool := (.node gPool2p29_pool29Part0277
    gPool2p29_pool29Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0280 : BasePool := (.leaf ⟨((-765, 102, -5814), (-3990,
    -4275, 450), (-4230, 4014, 627)), 0, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0281 : BasePool := (.leaf ⟨((-4125, 3222, 2646), (3510,
    675,
    4650), (2250, 4854, -2403)), 0, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0282 : BasePool := (.node gPool2p29_pool29Part0280
    gPool2p29_pool29Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0283 : BasePool := (.node gPool2p29_pool29Part0279
    gPool2p29_pool29Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0284 : BasePool := (.node gPool2p29_pool29Part0276
    gPool2p29_pool29Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0285 : BasePool := (.node gPool2p29_pool29Part0269
    gPool2p29_pool29Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0286 : BasePool := (.leaf ⟨((2205, -426, -5418), (-3990,
    3843, -1926), (3690, 4410,
    1155)), 0, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0287 : BasePool := (.leaf ⟨((1255, -4340, -3740), (5540,
    1895, -340), (1460, -3460,
    4505)), 1, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0288 : BasePool := (.node gPool2p29_pool29Part0286
    gPool2p29_pool29Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0289 : BasePool := (.leaf ⟨((415, 1480, -5660), (5560,
    -1865, -80), (-1820, -5360,
    -1535)), 1, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0290 : BasePool := (.leaf ⟨((4735, -80, 3460), (-3440,
    535,
    4720), (-380, -5840, 385)), 1,
    0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0291 : BasePool := (.node gPool2p29_pool29Part0289
    gPool2p29_pool29Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0292 : BasePool := (.node gPool2p29_pool29Part0288
    gPool2p29_pool29Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0293 : BasePool := (.leaf ⟨((-4385, -2600, -2900),
    (-3400,
    425, 4760), (-1900, 5240,
    -1825)), 1, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0294 : BasePool := (.leaf ⟨((-1375, -2200, 5260), (-5000,
    -2135, -2200), (2740, -5000,
    -1375)), 2, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0295 : BasePool := (.node gPool2p29_pool29Part0293
    gPool2p29_pool29Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0296 : BasePool := (.leaf ⟨((5705, 560, 1240), (-560,
    -3905,
    4340), (1240, -4340,
    -3745)), 2, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0297 : BasePool := (.leaf ⟨((-535, 5840, -80), (4720,
    385,
    -3460), (-3440, -380, -4735)),
    2, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0298 : BasePool := (.node gPool2p29_pool29Part0296
    gPool2p29_pool29Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0299 : BasePool := (.node gPool2p29_pool29Part0295
    gPool2p29_pool29Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0300 : BasePool := (.node gPool2p29_pool29Part0292
    gPool2p29_pool29Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0301 : BasePool := (.leaf ⟨((-2585, -3860, -3580),
    (-2980,
    -2215, 4540),
    (-4340, 3820, -985)), 2, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0302 : BasePool := (.leaf ⟨((-2615, -320, 5240), (3040,
    -4865, 1220), (4280,
    3260, 2335)), 2, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0303 : BasePool := (.node gPool2p29_pool29Part0301
    gPool2p29_pool29Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0304 : BasePool := (.leaf ⟨((-1535, -1820, 5360), (-5660,
    415, -1480), (80,
    -5560, -1865)), 2, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0305 : BasePool := (.leaf ⟨((-3785, -1760, -4120),
    (-4480,
    1535, 3460), (40, 5380,
    -2335)), 2, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0306 : BasePool := (.node gPool2p29_pool29Part0304
    gPool2p29_pool29Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0307 : BasePool := (.node gPool2p29_pool29Part0303
    gPool2p29_pool29Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0308 : BasePool := (.leaf ⟨((2335, -4120, 3460), (40,
    3785,
    4480),
    (-5380, -1760, 1535)), 3, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0309 : BasePool := (.leaf ⟨((-95, 4940, 3160), (4660,
    -1855,
    3040), (3560,
    2560, -3895)), 3, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0310 : BasePool := (.node gPool2p29_pool29Part0308
    gPool2p29_pool29Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0311 : BasePool := (.leaf ⟨((-4825, -3260, -700), (2740,
    -3175, -4100),
    (1900, -3700, 4135)), 3, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0312 : BasePool := (.leaf ⟨((-985, -140, -5780), (1180,
    5735, -340), (5660,
    -1220, -935)), 4, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0313 : BasePool := (.node gPool2p29_pool29Part0311
    gPool2p29_pool29Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0314 : BasePool := (.node gPool2p29_pool29Part0310
    gPool2p29_pool29Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0315 : BasePool := (.node gPool2p29_pool29Part0307
    gPool2p29_pool29Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0316 : BasePool := (.node gPool2p29_pool29Part0300
    gPool2p29_pool29Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0317 : BasePool := (.node gPool2p29_pool29Part0285
    gPool2p29_pool29Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0318 : BasePool := (.leaf ⟨((3145, -1360,
    4760), (-1040, -5695, -940), (4840, -340, -3295)), 4, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0319 : BasePool := (.leaf ⟨((1255, 4340, 3740),
    (-5540, 1895, -340), (-1460, -3460, 4505)), 4, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0320 : BasePool := (.node gPool2p29_pool29Part0318
    gPool2p29_pool29Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0321 : BasePool := (.leaf ⟨((-1055, 3140,
    -4840), (-1540, -4895, -2840), (-5560, 760, 1705)), 4, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0322 : BasePool := (.leaf ⟨((-4265, -3640,
    -1720), (-1880, -415, 5540), (-3560, 4580, -865)), 4, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0323 : BasePool := (.node gPool2p29_pool29Part0321
    gPool2p29_pool29Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0324 : BasePool := (.node gPool2p29_pool29Part0320
    gPool2p29_pool29Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0325 : BasePool := (.leaf ⟨((385, 380, 5840), (-3460,
    4735,
    -80), (-4720, -3440, 535)), 4, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0326 : BasePool := (.leaf ⟨((-2975,
    -4900, -1240), (-1700, -385, 5600), (-4760, 3200, -1225)), 4, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0327 : BasePool := (.node gPool2p29_pool29Part0325
    gPool2p29_pool29Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0328 : BasePool := (.leaf ⟨((-4515, -3690, -630), (1638,
    -2835, 4866), (-3366, 3570, 3213)), 0, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0329 : BasePool := (.leaf ⟨((-819, -3330, -4758), (-4590,
    3315, -1530), (3558, 3510, -3069)), 0, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0330 : BasePool := (.node gPool2p29_pool29Part0328
    gPool2p29_pool29Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0331 : BasePool := (.node gPool2p29_pool29Part0327
    gPool2p29_pool29Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0332 : BasePool := (.node gPool2p29_pool29Part0324
    gPool2p29_pool29Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0333 : BasePool := (.leaf ⟨((3789, -2910, -3402), (-2370,
    -5085, 1710), (-3798, 270, -4461)), 0, 3,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0334 : BasePool := (.leaf ⟨((1965, -2790, -4770), (-1962,
    -5085, 2166), (-5166, 870, -2637)), 0, 3, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0335 : BasePool := (.node gPool2p29_pool29Part0333
    gPool2p29_pool29Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0336 : BasePool := (.leaf ⟨((-2019, 3042, -4590), (-1458,
    4419, 3570), (5310, 2370, -765)), 0, 4, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0337 : BasePool := (.leaf ⟨((-4275, -450, -3990), (-4014,
    627, 4230), (102, 5814, -765)), 0, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0338 : BasePool := (.node gPool2p29_pool29Part0336
    gPool2p29_pool29Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0339 : BasePool := (.node gPool2p29_pool29Part0335
    gPool2p29_pool29Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0340 : BasePool := (.leaf ⟨((-2205, 3690, 3990), (-1926,
    -4557, 3150), (5082, -126, 2925)), 0, 4,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0341 : BasePool := (.leaf ⟨((765, -2142, -5406), (5310,
    -1965, 1530), (-2370, -5094, 1683)), 0, 5, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0342 : BasePool := (.node gPool2p29_pool29Part0340
    gPool2p29_pool29Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0343 : BasePool := (.leaf ⟨((-765, -102, 5814), (3990,
    -4275, 450), (4230, 4014, 627)), 0, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0344 : BasePool := (.leaf ⟨((-2835, -210, -5130), (3570,
    4131, -2142), (3690, -4158, -1869)), 0, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0345 : BasePool := (.node gPool2p29_pool29Part0343
    gPool2p29_pool29Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0346 : BasePool := (.node gPool2p29_pool29Part0342
    gPool2p29_pool29Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0347 : BasePool := (.node gPool2p29_pool29Part0339
    gPool2p29_pool29Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0348 : BasePool := (.node gPool2p29_pool29Part0332
    gPool2p29_pool29Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0349 : BasePool := (.leaf ⟨((-675, 18, -5826), (5490,
    1965,
    -630), (1950, -5526,
    -243)), 0, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0350 : BasePool := (.leaf ⟨((-45, 4734, 3462), (5310,
    -1437,
    2034), (2490, 3150, -4275)),
    0, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0351 : BasePool := (.node gPool2p29_pool29Part0349
    gPool2p29_pool29Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0352 : BasePool := (.leaf ⟨((-3315, 3330, -3510), (4590,
    819, -3558), (-1530, -4758,
    -3069)), 0, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0353 : BasePool := (.leaf ⟨((4275, 2922, 2754), (-2490,
    5085, -1530), (-3150, -54,
    4947)), 0, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0354 : BasePool := (.node gPool2p29_pool29Part0352
    gPool2p29_pool29Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0355 : BasePool := (.node gPool2p29_pool29Part0351
    gPool2p29_pool29Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0356 : BasePool := (.leaf ⟨((3315, 4590, 1530), (-4770,
    3411, 102), (-810,
    -1302, 5661)), 0, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0357 : BasePool := (.leaf ⟨((-1965, 1962, -5166), (2790,
    5085, 870), (4770, -2166,
    -2637)), 0, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0358 : BasePool := (.node gPool2p29_pool29Part0356
    gPool2p29_pool29Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0359 : BasePool := (.leaf ⟨((-4995, -1458, -2706), (990,
    4125, -4050), (2910,
    -3906, -3267)), 0, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0360 : BasePool := (.leaf ⟨((-5665, -340, -1480), (980,
    -5185, -2560), (-1160,
    -2720, 5065)), 1, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0361 : BasePool := (.node gPool2p29_pool29Part0359
    gPool2p29_pool29Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0362 : BasePool := (.node gPool2p29_pool29Part0358
    gPool2p29_pool29Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0363 : BasePool := (.node gPool2p29_pool29Part0355
    gPool2p29_pool29Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0364 : BasePool := (.leaf ⟨((1535, 1760, -5380), (-4480,
    3785, -40), (3460, 4120, 2335)), 1, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0365 : BasePool := (.leaf ⟨((-1055, -3140, 4840), (1540,
    -4895,
    -2840), (5560, 760, 1705)), 1, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0366 : BasePool := (.node gPool2p29_pool29Part0364
    gPool2p29_pool29Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0367 : BasePool := (.leaf ⟨((1255, -5540, -1460), (-4340,
    -1895, 3460), (-3740, 340, -4505)), 1, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0368 : BasePool := (.leaf ⟨((-2135, 2200, -5000), (5000,
    -1375,
    -2740), (-2200, -5260, -1375)), 1, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0369 : BasePool := (.node gPool2p29_pool29Part0367
    gPool2p29_pool29Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0370 : BasePool := (.node gPool2p29_pool29Part0366
    gPool2p29_pool29Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0371 : BasePool := (.leaf ⟨((-1855, -3040, -4660),
    (-2560, -3895, 3560), (-4940, 3160, -95)), 1, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0372 : BasePool := (.leaf ⟨((65, -2860, 5120), (5420,
    1985, 1040), (-2240, 4720, 2665)), 1, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0373 : BasePool := (.node gPool2p29_pool29Part0371
    gPool2p29_pool29Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0374 : BasePool := (.leaf ⟨((535, 4720, 3440), (-5840,
    385, 380), (80, -3460, 4735)), 2, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0375 : BasePool := (.leaf ⟨((-2135, 2200, 5000), (5000,
    -1375,
    2740), (2200, 5260, -1375)), 2, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0376 : BasePool := (.node gPool2p29_pool29Part0374
    gPool2p29_pool29Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0377 : BasePool := (.node gPool2p29_pool29Part0373
    gPool2p29_pool29Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0378 : BasePool := (.node gPool2p29_pool29Part0370
    gPool2p29_pool29Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0379 : BasePool := (.node gPool2p29_pool29Part0363
    gPool2p29_pool29Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0380 : BasePool := (.node gPool2p29_pool29Part0348
    gPool2p29_pool29Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0381 : BasePool := (.node gPool2p29_pool29Part0317
    gPool2p29_pool29Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0382 : BasePool := (.leaf ⟨((65, 5120, 2860), (-2240,
    2665,
    -4720), (-5420, -1040, 1985)), 2, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0383 : BasePool := (.leaf ⟨((2975, 3740, 3400), (-3740,
    -1025, 4400), (3400, -4400, 1865)), 2, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0384 : BasePool := (.node gPool2p29_pool29Part0382
    gPool2p29_pool29Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0385 : BasePool := (.leaf ⟨((-1225, -5600, -1240), (3200,
    385, -4900), (4760, -1700, 2975)), 3, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0386 : BasePool := (.leaf ⟨((-5185, -980, -2560), (340,
    -5665, 1480), (-2720, 1160, 5065)), 3, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0387 : BasePool := (.node gPool2p29_pool29Part0385
    gPool2p29_pool29Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0388 : BasePool := (.node gPool2p29_pool29Part0384
    gPool2p29_pool29Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0389 : BasePool := (.leaf ⟨((-3895, 3040, 3160), (2560,
    -1855, 4940), (3560, 4660, -95)), 4, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0390 : BasePool := (.leaf ⟨((-1855, 3040, 4660), (2560,
    -3895, 3560), (4940, 3160, -95)), 4, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0391 : BasePool := (.node gPool2p29_pool29Part0389
    gPool2p29_pool29Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0392 : BasePool := (.leaf ⟨((-3789, 2370, -3798), (2910,
    5085, 270), (3402, -1710, -4461)), 0, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0393 : BasePool := (.leaf ⟨((675, -3510, -4650), (-3222,
    -4125, 2646), (-4854, 2250, -2403)), 0, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0394 : BasePool := (.node gPool2p29_pool29Part0392
    gPool2p29_pool29Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0395 : BasePool := (.node gPool2p29_pool29Part0391
    gPool2p29_pool29Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0396 : BasePool := (.node gPool2p29_pool29Part0388
    gPool2p29_pool29Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0397 : BasePool := (.leaf ⟨((-4461, -1710, -3402), (-270,
    -5085, 2910), (-3798, 2370, 3789)), 0, 3,
    13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0398 : BasePool := (.leaf ⟨((-1965, -3330, -4410),
    (-4014,
    4077, -1290), (3798, 2586, -3645)), 0, 4, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0399 : BasePool := (.node gPool2p29_pool29Part0397
    gPool2p29_pool29Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0400 : BasePool := (.leaf ⟨((5571, 1722, 630), (-1722,
    4221,
    3690), (630, -3690, 4515)), 0, 4, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0401 : BasePool := (.leaf ⟨((3267, -2706, 4050), (-2910,
    -4995, -990), (3906, -1458, -4125)), 0, 4, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0402 : BasePool := (.node gPool2p29_pool29Part0400
    gPool2p29_pool29Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0403 : BasePool := (.node gPool2p29_pool29Part0399
    gPool2p29_pool29Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0404 : BasePool := (.leaf ⟨((-5661, -1302, -810), (102,
    -3411, 4770), (-1530, 4590, 3315)),
    0, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0405 : BasePool := (.leaf ⟨((-45, 2754, -5178), (1710,
    -4947, -2646), (-5610, -1530, -765)), 0, 5,
    3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0406 : BasePool := (.node gPool2p29_pool29Part0404
    gPool2p29_pool29Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0407 : BasePool := (.leaf ⟨((-2835, 210, 5130), (-3570,
    4131, -2142), (-3690, -4158, -1869)), 0,
    5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0408 : BasePool := (.leaf ⟨((-1485, -210, 5670), (-210,
    5859, 162), (-5670, -162, -1491)), 0, 5, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0409 : BasePool := (.node gPool2p29_pool29Part0407
    gPool2p29_pool29Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0410 : BasePool := (.node gPool2p29_pool29Part0406
    gPool2p29_pool29Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0411 : BasePool := (.node gPool2p29_pool29Part0403
    gPool2p29_pool29Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0412 : BasePool := (.node gPool2p29_pool29Part0396
    gPool2p29_pool29Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0413 : BasePool := (.leaf ⟨((-1485, 210, -5670), (210,
    5859,
    162), (5670,
    -162, -1491)), 0, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0414 : BasePool := (.leaf ⟨((2205, -558, -5406), (4590,
    3315, 1530), (2910, -4806,
    1683)), 0, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0415 : BasePool := (.node gPool2p29_pool29Part0413
    gPool2p29_pool29Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0416 : BasePool := (.leaf ⟨((-1965, 1530, 5310), (-630,
    -5661, 1398), (5490, -102,
    2061)), 0, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0417 : BasePool := (.leaf ⟨((1485, 3570, -4410), (3570,
    -4131, -2142), (-4410, -2142,
    -3219)), 0, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0418 : BasePool := (.node gPool2p29_pool29Part0416
    gPool2p29_pool29Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0419 : BasePool := (.node gPool2p29_pool29Part0415
    gPool2p29_pool29Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0420 : BasePool := (.leaf ⟨((-5085, -2166, -1962), (870,
    2637, -5166),
    (2790, -4770, -1965)), 0, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0421 : BasePool := (.leaf ⟨((-45, -5742, -1194), (1710,
    -1155, 5490),
    (-5610, -306, 1683)), 0, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0422 : BasePool := (.node gPool2p29_pool29Part0420
    gPool2p29_pool29Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0423 : BasePool := (.leaf ⟨((-675, -18, -5826), (-5490,
    1965, 630),
    (1950, 5526, -243)), 0, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0424 : BasePool := (.leaf ⟨((-45, 5514, 1998), (2490,
    1827,
    -4986), (-5310,
    810, -2355)), 0, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0425 : BasePool := (.node gPool2p29_pool29Part0423
    gPool2p29_pool29Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0426 : BasePool := (.node gPool2p29_pool29Part0422
    gPool2p29_pool29Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0427 : BasePool := (.node gPool2p29_pool29Part0419
    gPool2p29_pool29Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0428 : BasePool := (.leaf ⟨((-765, 3762, 4434), (4590,
    -2355, 2790), (3570, 3834, -2637)), 0, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0429 : BasePool := (.leaf ⟨((2975, 3740, 3400), (-740,
    4225,
    -4000), (-5000, 1600, 2615)), 2, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0430 : BasePool := (.node gPool2p29_pool29Part0428
    gPool2p29_pool29Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0431 : BasePool := (.leaf ⟨((-3145, -4840, -1040), (4760,
    -3295, 940), (-1360, -340, 5695)), 2, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0432 : BasePool := (.leaf ⟨((5185, 2740, 80), (-2380,
    4415,
    3040), (1360, -2720, 5015)), 2, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0433 : BasePool := (.node gPool2p29_pool29Part0431
    gPool2p29_pool29Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0434 : BasePool := (.node gPool2p29_pool29Part0430
    gPool2p29_pool29Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0435 : BasePool := (.leaf ⟨((1255, 5540, 1460),
    (4340, -1895, 3460), (3740, 340, -4505)), 4, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0436 : BasePool := (.leaf ⟨((765, 1530, -5610), (2826,
    -5043, -990), (-5082, -2574, -1395)), 0, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0437 : BasePool := (.node gPool2p29_pool29Part0435
    gPool2p29_pool29Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0438 : BasePool := (.leaf ⟨((-3213, 1734, 4590),
    (1290, -4995, 2790), (4734, 2538, 2355)), 0, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0439 : BasePool := (.leaf ⟨((1485, -3570, 4410), (-3570,
    -4131, -2142), (4410, -2142, -3219)), 0, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0440 : BasePool := (.node gPool2p29_pool29Part0438
    gPool2p29_pool29Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0441 : BasePool := (.node gPool2p29_pool29Part0437
    gPool2p29_pool29Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0442 : BasePool := (.node gPool2p29_pool29Part0434
    gPool2p29_pool29Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0443 : BasePool := (.node gPool2p29_pool29Part0427
    gPool2p29_pool29Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0444 : BasePool := (.node gPool2p29_pool29Part0412
    gPool2p29_pool29Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0445 : BasePool := (.leaf ⟨((-45, 5742, 1194), (-1710,
    -1155, 5490), (5610, -306, 1683)), 0, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0446 : BasePool := (.leaf ⟨((1155, -1926, 5418), (4410,
    3843, 426), (-3690, 3990, 2205)), 0, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0447 : BasePool := (.node gPool2p29_pool29Part0445
    gPool2p29_pool29Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0448 : BasePool := (.leaf ⟨((-4249, -2380, -3268),
    (-2732,
    5185, -224), (2980, 1360, -4865)), 1, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0449 : BasePool := (.leaf ⟨((-1367, 4120, -3944), (3560,
    3785, 2720), (4456, -1760, -3383)), 1, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0450 : BasePool := (.node gPool2p29_pool29Part0448
    gPool2p29_pool29Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0451 : BasePool := (.node gPool2p29_pool29Part0447
    gPool2p29_pool29Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0452 : BasePool := (.leaf ⟨((439, -80, 5848), (752,
    -5815,
    -136), (5800, 760, -425)), 1, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0453 : BasePool := (.leaf ⟨((-2777, 4900, 1636), (-3460,
    -385, -4720), (-3836, -3200, 3073)), 1, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0454 : BasePool := (.node gPool2p29_pool29Part0452
    gPool2p29_pool29Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0455 : BasePool := (.leaf ⟨((1319, -4660, 3308), (-5492,
    -95, 2056), (-1580, -3560, -4385)), 1, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0456 : BasePool := (.leaf ⟨((-3521, 4180, 2128), (-3572,
    -665, -4604), (-3040, -4060, 2945)), 1, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0457 : BasePool := (.node gPool2p29_pool29Part0455
    gPool2p29_pool29Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0458 : BasePool := (.node gPool2p29_pool29Part0454
    gPool2p29_pool29Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0459 : BasePool := (.node gPool2p29_pool29Part0451
    gPool2p29_pool29Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0460 : BasePool := (.leaf ⟨((5695, 1360, 340), (-544,
    3455,
    -4708), (-1292, 4540, 3481)), 1, 3, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0461 : BasePool := (.leaf ⟨((-4249, -3268, -2380), (2980,
    -4865, 1360), (-2732, -224, 5185)), 1, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0462 : BasePool := (.node gPool2p29_pool29Part0460
    gPool2p29_pool29Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0463 : BasePool := (.leaf ⟨((-1975, -2800, 4760), (-5488,
    1559, -1360), (-616, -4912, -3145)), 1, 4, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0464 : BasePool := (.leaf ⟨((4777, 3064, 1480), (-136,
    -2377, 5360), (3400, -4400, -1865)), 1, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0465 : BasePool := (.node gPool2p29_pool29Part0463
    gPool2p29_pool29Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0466 : BasePool := (.node gPool2p29_pool29Part0462
    gPool2p29_pool29Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0467 : BasePool := (.leaf ⟨((2975, 5000, 740), (-952,
    -289,
    5780), (4964, -3052, 665)), 1, 4, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0468 : BasePool := (.leaf ⟨((-5185, -1360, -2380),
    (-2240,
    -833, 5356), (-1580, 5644, 217)), 1, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0469 : BasePool := (.node gPool2p29_pool29Part0467
    gPool2p29_pool29Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0470 : BasePool := (.leaf ⟨((3785, 1064, 4352), (40,
    -5705,
    1360), (4480, -848, -3689)), 1, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0471 : BasePool := (.leaf ⟨((1535, -4672, -3196), (80,
    3329,
    -4828), (5660, 1220, 935)), 1, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0472 : BasePool := (.node gPool2p29_pool29Part0470
    gPool2p29_pool29Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0473 : BasePool := (.node gPool2p29_pool29Part0469
    gPool2p29_pool29Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0474 : BasePool := (.node gPool2p29_pool29Part0466
    gPool2p29_pool29Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0475 : BasePool := (.node gPool2p29_pool29Part0459
    gPool2p29_pool29Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0476 : BasePool := (.leaf ⟨((2135, -1240, -5320), (2200,
    -5033, 2056), (-5000, -2744,
    -1367)), 1, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0477 : BasePool := (.leaf ⟨((385, -3200, 4900), (-2000,
    4543, 3124), (-5500, -1876, -793)),
    1, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0478 : BasePool := (.node gPool2p29_pool29Part0476
    gPool2p29_pool29Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0479 : BasePool := (.leaf ⟨((3935, 4340, -280), (-4340,
    3943, 124), (280, 124, 5857)), 1,
    5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0480 : BasePool := (.leaf ⟨((935, -340, 5780), (5260,
    2497,
    -704), (-2420, 5296, 703)), 1, 5, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0481 : BasePool := (.node gPool2p29_pool29Part0479
    gPool2p29_pool29Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0482 : BasePool := (.node gPool2p29_pool29Part0478
    gPool2p29_pool29Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0483 : BasePool := (.leaf ⟨((-5185, 2144, -1708), (1360,
    5185, 2380), (2380, 1708, -5081)),
    1, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0484 : BasePool := (.leaf ⟨((-2975, 952, -4964), (3400,
    4639, -1148), (3740, -3460, -2905)), 1, 5,
    17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0485 : BasePool := (.node gPool2p29_pool29Part0483
    gPool2p29_pool29Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0486 : BasePool := (.leaf ⟨((2615, 2936, 4352), (-1160,
    5065, -2720), (-5120, 352, 2839)), 1, 6,
    1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0487 : BasePool := (.leaf ⟨((-4385, 1900, 3400), (-340,
    -5287, 2516), (3880, 1684, 4063)), 1, 6, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0488 : BasePool := (.node gPool2p29_pool29Part0486
    gPool2p29_pool29Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0489 : BasePool := (.node gPool2p29_pool29Part0485
    gPool2p29_pool29Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0490 : BasePool := (.node gPool2p29_pool29Part0482
    gPool2p29_pool29Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0491 : BasePool := (.leaf ⟨((385, -5600, -1700), (-2000,
    -1727, 5236), (-5500, 236,
    -2023)), 1, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0492 : BasePool := (.leaf ⟨((4135, -1820, -3740), (700,
    5503, -1904), (4100, 896, 4097)),
    1, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0493 : BasePool := (.node gPool2p29_pool29Part0491
    gPool2p29_pool29Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0494 : BasePool := (.leaf ⟨((3415, 3976, 2632), (-3640,
    4265, -1720), (-3080, -632, 4951)),
    1, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0495 : BasePool := (.leaf ⟨((865, 100, 5800), (-5540,
    1753,
    796), (-1720, -5596, 353)), 1, 6, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0496 : BasePool := (.node gPool2p29_pool29Part0494
    gPool2p29_pool29Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0497 : BasePool := (.node gPool2p29_pool29Part0493
    gPool2p29_pool29Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0498 : BasePool := (.leaf ⟨((4135, 1900, 3700), (-2860,
    5087, 584), (-3020, -2216, 4513)),
    1, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0499 : BasePool := (.leaf ⟨((2215, 4540, 2980), (-5380,
    2273, 536), (-740, -2936, 5023)), 1, 6, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0500 : BasePool := (.node gPool2p29_pool29Part0498
    gPool2p29_pool29Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0501 : BasePool := (.leaf ⟨((-5705, -1328, -296), (560,
    -1129, -5728), (1240, -5600, 1225)), 1, 6,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0502 : BasePool := (.leaf ⟨((2023, 5236, 1700), (-236,
    -1727, 5600), (5500, -2000, -385)), 2, 4, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0503 : BasePool := (.node gPool2p29_pool29Part0501
    gPool2p29_pool29Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0504 : BasePool := (.node gPool2p29_pool29Part0500
    gPool2p29_pool29Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0505 : BasePool := (.node gPool2p29_pool29Part0497
    gPool2p29_pool29Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0506 : BasePool := (.node gPool2p29_pool29Part0490
    gPool2p29_pool29Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0507 : BasePool := (.node gPool2p29_pool29Part0475
    gPool2p29_pool29Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0508 : BasePool := (.node gPool2p29_pool29Part0444
    gPool2p29_pool29Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0509 : BasePool := (.node gPool2p29_pool29Part0381
    gPool2p29_pool29Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29Part0510 : BasePool := (.node gPool2p29_pool29Part0254
    gPool2p29_pool29Part0509)

/-- Generated certificate root. -/
noncomputable def pool29 : BasePool := gPool2p29_pool29Part0510

theorem pool29_ok : poolValid 17 23 dirs17 dirs23 pool29 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
