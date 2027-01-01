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
noncomputable abbrev gPool2p29_pool29_part_0000 : BasePool := (.leaf ⟨((-425, 3400, 4760), (2632,
    -4151, 3200), (5224, 2368, -1225)), 2, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0001 : BasePool := (.leaf ⟨((765, 3570, -4590), (2370,
    -4419,
    -3042), (-5310, -1458, -2019)), 0, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0002 : BasePool := (.node gPool2p29_pool29_part_0000
    gPool2p29_pool29_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0003 : BasePool := (.leaf ⟨((5085, 2790, 870), (-1530,
    4029,
    -3978), (-2490, 3222, 4221)), 0, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0004 : BasePool := (.leaf ⟨((4275, 2754, -2922), (3150,
    -4947, -54),
    (-2490, -1530, -5085)), 0, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0005 : BasePool := (.node gPool2p29_pool29_part_0003
    gPool2p29_pool29_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0006 : BasePool := (.node gPool2p29_pool29_part_0002
    gPool2p29_pool29_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0007 : BasePool := (.leaf ⟨((3689, -1360, 4352), (-3248,
    3145, 3736), (-3200, -4760, 1225)), 1, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0008 : BasePool := (.leaf ⟨((-5119, -2608, -1180), (2720,
    -5185, -340), (-892, -844, 5735)), 1, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0009 : BasePool := (.node gPool2p29_pool29_part_0007
    gPool2p29_pool29_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0010 : BasePool := (.leaf ⟨((4249, -3668, 1700), (-940,
    -3295, -4760), (3932, 3176, -2975)), 2, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0011 : BasePool := (.leaf ⟨((4375, -3200, 2240), (-128,
    -3479,
    -4720), (3904, 3472, -2665)), 2, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0012 : BasePool := (.node gPool2p29_pool29_part_0010
    gPool2p29_pool29_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0013 : BasePool := (.node gPool2p29_pool29_part_0009
    gPool2p29_pool29_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0014 : BasePool := (.node gPool2p29_pool29_part_0006
    gPool2p29_pool29_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0015 : BasePool := (.leaf ⟨((-2401, -3400,
    4132), (-5032, 2975, -476), (-1820, -3740, -4135)), 2, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0016 : BasePool := (.leaf ⟨((1825, 5548, 536),
    (-1900, 89, 5548), (5240, -1900, 1825)), 2, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0017 : BasePool := (.node gPool2p29_pool29_part_0015
    gPool2p29_pool29_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0018 : BasePool := (.leaf ⟨((2201, 1060, -5332),
    (-4868, 2945, -1424), (2420, 4960, 1985)), 3, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0019 : BasePool := (.leaf ⟨((4897, -2860, -1496), (2860,
    2585, 4420), (-1496, -4420, 3553)), 3, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0020 : BasePool := (.node gPool2p29_pool29_part_0018
    gPool2p29_pool29_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0021 : BasePool := (.node gPool2p29_pool29_part_0017
    gPool2p29_pool29_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0022 : BasePool := (.leaf ⟨((-919, 2992,
    -4960), (80, -5015, -3040), (-5792, -544, 745)), 3, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0023 : BasePool := (.leaf ⟨((-115, -1150, -5750),
    (3910, -4301, 782), (-4370, -3818, 851)), 2, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0024 : BasePool := (.node gPool2p29_pool29_part_0022
    gPool2p29_pool29_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0025 : BasePool := (.leaf ⟨((-851, 782, -5750),
    (3818, -4301, -1150), (-4370, -3910, 115)), 3, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0026 : BasePool := (.leaf ⟨((-765, -3990, 4230), (5610,
    -1629, -522), (1530, 3978, 4029)), 0, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0027 : BasePool := (.node gPool2p29_pool29_part_0025
    gPool2p29_pool29_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0028 : BasePool := (.node gPool2p29_pool29_part_0024
    gPool2p29_pool29_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0029 : BasePool := (.node gPool2p29_pool29_part_0021
    gPool2p29_pool29_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0030 : BasePool := (.node gPool2p29_pool29_part_0014
    gPool2p29_pool29_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0031 : BasePool := (.leaf ⟨((765, 5406, -2142), (-2370,
    -1683, -5094), (-5310, 1530, 1965)), 0, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0032 : BasePool := (.leaf ⟨((2355, -3762, 3834), (4590,
    -765, -3570), (2790, 4434, 2637)), 0, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0033 : BasePool := (.node gPool2p29_pool29_part_0031
    gPool2p29_pool29_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0034 : BasePool := (.leaf ⟨((4415, -2380, 3040), (532,
    -4199, -4060), (3824, 3332, -2945)), 2, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0035 : BasePool := (.leaf ⟨((-1063, 980, -5684), (980,
    -5665, -1160), (-5684, -1160, 863)), 2, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0036 : BasePool := (.node gPool2p29_pool29_part_0034
    gPool2p29_pool29_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0037 : BasePool := (.node gPool2p29_pool29_part_0033
    gPool2p29_pool29_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0038 : BasePool := (.leaf ⟨((-4865, -3268, -224), (-2980,
    4249, 2732), (-1360, 2380, -5185)), 3, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0039 : BasePool := (.leaf ⟨((-935, 1220, -5660), (4420,
    -3553, -1496), (-3740, -4504, -353)), 3, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0040 : BasePool := (.node gPool2p29_pool29_part_0038
    gPool2p29_pool29_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0041 : BasePool := (.leaf ⟨((-5015, 2720, 1360), (1888,
    4841, -2720), (-2384, -1888, -5015)), 3, 4, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0042 : BasePool := (.leaf ⟨((3007, 5024, 340), (976,
    -193,
    -5780), (-4940, 3020, -935)), 3, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0043 : BasePool := (.node gPool2p29_pool29_part_0041
    gPool2p29_pool29_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0044 : BasePool := (.node gPool2p29_pool29_part_0040
    gPool2p29_pool29_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0045 : BasePool := (.node gPool2p29_pool29_part_0037
    gPool2p29_pool29_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0046 : BasePool := (.leaf ⟨((3295, 4076, 2632), (-940,
    -2585, 5180), (4760, -3332, -799)),
    3, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0047 : BasePool := (.leaf ⟨((-2355, -4590, 2790), (-810,
    3315, 4770), (-5310, 1530, -1965)), 0, 0,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0048 : BasePool := (.node gPool2p29_pool29_part_0046
    gPool2p29_pool29_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0049 : BasePool := (.leaf ⟨((-935, -5780, 340), (5660,
    -985,
    -1180), (1220, 140, 5735)), 1, 0,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0050 : BasePool := (.leaf ⟨((-3645, -210, -4590), (1614,
    5427, -1530), (4302, -2214, -3315)), 0, 1, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0051 : BasePool := (.node gPool2p29_pool29_part_0049
    gPool2p29_pool29_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0052 : BasePool := (.node gPool2p29_pool29_part_0048
    gPool2p29_pool29_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0053 : BasePool := (.leaf ⟨((4351, 2368, -3140), (-80,
    4735,
    3460), (3932, -2524, 3545)), 1,
    1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0054 : BasePool := (.leaf ⟨((857, -1276, 5660), (-1724,
    5407, 1480), (-5540, -1880, 415)), 1, 4, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0055 : BasePool := (.node gPool2p29_pool29_part_0053
    gPool2p29_pool29_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0056 : BasePool := (.leaf ⟨((-2023, -2380, -4964),
    (-3820,
    4415, -560), (3964, 3040, -3073)), 2, 2,
    14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0057 : BasePool := (.leaf ⟨((2585, 5252, 364), (-1820,
    511,
    5552), (4940, -2560, 1855)), 2, 6, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0058 : BasePool := (.node gPool2p29_pool29_part_0056
    gPool2p29_pool29_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0059 : BasePool := (.node gPool2p29_pool29_part_0055
    gPool2p29_pool29_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0060 : BasePool := (.node gPool2p29_pool29_part_0052
    gPool2p29_pool29_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0061 : BasePool := (.node gPool2p29_pool29_part_0045
    gPool2p29_pool29_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0062 : BasePool := (.node gPool2p29_pool29_part_0030
    gPool2p29_pool29_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0063 : BasePool := (.leaf ⟨((-863, -4120, 4084), (-4280,
    -2335,
    -3260), (3916, -3460, -2663)), 3, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0064 : BasePool := (.leaf ⟨((-935, 5660, -1220), (-3196,
    -1535,
    -4672), (-4828, -80, 3329)), 3, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0065 : BasePool := (.node gPool2p29_pool29_part_0063
    gPool2p29_pool29_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0066 : BasePool := (.leaf ⟨((-4865, -2980, 1360), (3268,
    -4249, 2380), (-224, 2732, 5185)), 3, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0067 : BasePool := (.leaf ⟨((4865, -1360, -2980), (-2480,
    -5015,
    -1760), (-2140, 2720, -4735)), 1, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0068 : BasePool := (.node gPool2p29_pool29_part_0066
    gPool2p29_pool29_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0069 : BasePool := (.node gPool2p29_pool29_part_0065
    gPool2p29_pool29_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0070 : BasePool := (.leaf ⟨((-95, 4660, -3560),
    (-4940, 1855, 2560), (3160, 3040, 3895)), 1, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0071 : BasePool := (.leaf ⟨((-5427, -2214, -210), (-1530,
    3315, 4590), (-1614, 4302, -3645)), 0, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0072 : BasePool := (.node gPool2p29_pool29_part_0070
    gPool2p29_pool29_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0073 : BasePool := (.leaf ⟨((3383, 3944, 2720),
    (-4456, 1367, 3560), (1760, -4120, 3785)), 1, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0074 : BasePool := (.leaf ⟨((5863, 100, -116), (-100,
    -865, -5800), (-116, 5800, -863)), 1, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0075 : BasePool := (.node gPool2p29_pool29_part_0073
    gPool2p29_pool29_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0076 : BasePool := (.node gPool2p29_pool29_part_0072
    gPool2p29_pool29_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0077 : BasePool := (.node gPool2p29_pool29_part_0069
    gPool2p29_pool29_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0078 : BasePool := (.leaf ⟨((1855,
    4660, 3040), (-916, -2905, 5012), (5488, -2060, -191)), 1, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0079 : BasePool := (.leaf ⟨((-2401, -4132,
    -3400), (1820, -4135, 3740), (-5032, 476, 2975)), 1, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0080 : BasePool := (.node gPool2p29_pool29_part_0078
    gPool2p29_pool29_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0081 : BasePool := (.leaf ⟨((-5449,
    -2032, 760), (-80, -1865, -5560), (2168, -5176, 1705)), 2, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0082 : BasePool := (.leaf ⟨((-5705, 1240,
    560), (296, -1225, 5728), (1328, 5600, 1129)), 2, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0083 : BasePool := (.node gPool2p29_pool29_part_0081
    gPool2p29_pool29_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0084 : BasePool := (.node gPool2p29_pool29_part_0080
    gPool2p29_pool29_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0085 : BasePool := (.leaf ⟨((289,
    340, -5848), (5548, -1895, 164), (-1880, -5540, -415)), 2, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0086 : BasePool := (.leaf ⟨((193, -3020,
    5024), (5780, 935, 340), (-976, 4940, 3007)), 2, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0087 : BasePool := (.node gPool2p29_pool29_part_0085
    gPool2p29_pool29_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0088 : BasePool := (.leaf ⟨((2585, 4940,
    -1820), (-4940, 2977, 1064), (1820, 1064, 5473)), 2, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0089 : BasePool := (.leaf ⟨((-1865, -80, 5560),
    (-5360, -1535, -1820), (1480, -5660, 415)), 1, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0090 : BasePool := (.node gPool2p29_pool29_part_0088
    gPool2p29_pool29_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0091 : BasePool := (.node gPool2p29_pool29_part_0087
    gPool2p29_pool29_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0092 : BasePool := (.node gPool2p29_pool29_part_0084
    gPool2p29_pool29_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0093 : BasePool := (.node gPool2p29_pool29_part_0077
    gPool2p29_pool29_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0094 : BasePool := (.leaf ⟨((2349, 2910, -4518), (5070,
    -2835, 810), (-1782, -4230, -3651)), 0, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0095 : BasePool := (.leaf ⟨((-675, 5598, -1614), (-5490,
    -1155, -1710), (-1950, 1314, 5373)), 0, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0096 : BasePool := (.node gPool2p29_pool29_part_0094
    gPool2p29_pool29_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0097 : BasePool := (.leaf ⟨((1151, -2032, 5380), (-4000,
    -4225, -740), (4132, -3524, -2215)), 2, 1, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0098 : BasePool := (.leaf ⟨((-5225, -2000, 1760), (-2608,
    4631, -2480), (-544, -2992, -5015)), 2, 1, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0099 : BasePool := (.node gPool2p29_pool29_part_0097
    gPool2p29_pool29_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0100 : BasePool := (.node gPool2p29_pool29_part_0096
    gPool2p29_pool29_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0101 : BasePool := (.leaf ⟨((1097, -4720, 3304), (4720,
    2665, 2240), (-3304, 2240, 4297)),
    2, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0102 : BasePool := (.leaf ⟨((2377, 1136, -5240), (-1936,
    5527, 320), (5000, 1600, 2615)), 3, 1, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0103 : BasePool := (.node gPool2p29_pool29_part_0101
    gPool2p29_pool29_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0104 : BasePool := (.leaf ⟨((4385, 3880, -340), (-3400,
    4063, 2516), (1900, -1684, 5287)), 3, 6, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0105 : BasePool := (.leaf ⟨((-2461, -5198, -1150), (598,
    989, -5750), (5290, -2530, 115)), 3, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0106 : BasePool := (.node gPool2p29_pool29_part_0104
    gPool2p29_pool29_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0107 : BasePool := (.node gPool2p29_pool29_part_0103
    gPool2p29_pool29_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0108 : BasePool := (.node gPool2p29_pool29_part_0100
    gPool2p29_pool29_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0109 : BasePool := (.leaf ⟨((-1485, -210, 5670), (4410,
    3645, 1290), (-3570, 4590, -765)),
    0, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0110 : BasePool := (.leaf ⟨((3391, -788, 4720), (-3020,
    4135, 2860), (-3712, -4084, 1985)), 1, 4,
    5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0111 : BasePool := (.node gPool2p29_pool29_part_0109
    gPool2p29_pool29_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0112 : BasePool := (.leaf ⟨((-3815, 4180, -1540), (-4268,
    -2849, 2840), (1276, 2968, 4895)), 2,
    1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0113 : BasePool := (.leaf ⟨((2019, -1458, 5310), (-3042,
    4419, 2370), (-4590, -3570, 765)), 0, 1, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0114 : BasePool := (.node gPool2p29_pool29_part_0112
    gPool2p29_pool29_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0115 : BasePool := (.node gPool2p29_pool29_part_0111
    gPool2p29_pool29_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0116 : BasePool := (.leaf ⟨((5085, -2490, -1530), (2922,
    4275, 2754), (-54, -3150, 4947)), 0,
    3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0117 : BasePool := (.leaf ⟨((-5633, -740, -1456), (1540,
    -665, -5620), (544, -5780, 833)), 2, 3, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0118 : BasePool := (.node gPool2p29_pool29_part_0116
    gPool2p29_pool29_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0119 : BasePool := (.leaf ⟨((5479, -1580, -1372), (-1972,
    -5185, -1904), (-700, 2240, -5375)), 2, 3,
    15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0120 : BasePool := (.leaf ⟨((425, -3400, -4760), (5576,
    -1207, 1360), (-1768, -4624, 3145)), 2, 1, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0121 : BasePool := (.node gPool2p29_pool29_part_0119
    gPool2p29_pool29_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0122 : BasePool := (.node gPool2p29_pool29_part_0118
    gPool2p29_pool29_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0123 : BasePool := (.node gPool2p29_pool29_part_0115
    gPool2p29_pool29_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0124 : BasePool := (.node gPool2p29_pool29_part_0108
    gPool2p29_pool29_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0125 : BasePool := (.node gPool2p29_pool29_part_0093
    gPool2p29_pool29_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0126 : BasePool := (.node gPool2p29_pool29_part_0062
    gPool2p29_pool29_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0127 : BasePool := (.leaf ⟨((-1955, -5474, 782), (-5290,
    2093, 1426), (-1610, -230, -5635)), 2, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0128 : BasePool := (.leaf ⟨((-4531, -1150, -3542),
    (-1610,
    5635,
    230), (3358, 1150, -4669)), 2, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0129 : BasePool := (.node gPool2p29_pool29_part_0127
    gPool2p29_pool29_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0130 : BasePool := (.leaf ⟨((3553, 1496, 4420), (-3400,
    -2975,
    3740), (3196, -4828, -935)), 3, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0131 : BasePool := (.leaf ⟨((-2975, 1240, 4900), (4760,
    -1225, 3200),
    (1700, 5600, -385)), 1, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0132 : BasePool := (.node gPool2p29_pool29_part_0130
    gPool2p29_pool29_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0133 : BasePool := (.node gPool2p29_pool29_part_0129
    gPool2p29_pool29_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0134 : BasePool := (.leaf ⟨((1255, -5540, 1460), (-4340,
    -1895, -3460), (3740, -340, -4505)), 2, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0135 : BasePool := (.leaf ⟨((5715, 270, -1290), (-1314,
    723,
    -5670), (-102, 5814, 765)), 0, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0136 : BasePool := (.node gPool2p29_pool29_part_0134
    gPool2p29_pool29_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0137 : BasePool := (.leaf ⟨((45, -2490, -5310), (-3462,
    4275,
    -2034), (4734, 3150, -1437)), 0, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0138 : BasePool := (.leaf ⟨((-1533, 2394, 5130), (5130,
    2835, 210),
    (-2394, 4542, -2835)), 0, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0139 : BasePool := (.node gPool2p29_pool29_part_0137
    gPool2p29_pool29_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0140 : BasePool := (.node gPool2p29_pool29_part_0136
    gPool2p29_pool29_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0141 : BasePool := (.node gPool2p29_pool29_part_0133
    gPool2p29_pool29_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0142 : BasePool := (.leaf ⟨((-765, 990, 5730),
    (-4590, -3651, 18), (3570, -4482, 1251)), 0, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0143 : BasePool := (.leaf ⟨((-2215, 740, -5380), (5420,
    665, -2140), (340, -5780, -935)), 1, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0144 : BasePool := (.node gPool2p29_pool29_part_0142
    gPool2p29_pool29_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0145 : BasePool := (.leaf ⟨((-2615, 1720, 4960), (1160,
    -5215, 2420), (5120, 2060, 1985)), 1, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0146 : BasePool := (.leaf ⟨((2975, 3740, -3400), (-3740,
    -1025,
    -4400), (-3400, 4400, 1865)), 1, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0147 : BasePool := (.node gPool2p29_pool29_part_0145
    gPool2p29_pool29_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0148 : BasePool := (.node gPool2p29_pool29_part_0144
    gPool2p29_pool29_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0149 : BasePool := (.leaf ⟨((-5661, -1398, -630),
    (102, 2061, -5490), (1530, -5310, -1965)), 0, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0150 : BasePool := (.leaf ⟨((-3789, 2370, 3798), (2910,
    5085, -270), (-3402, 1710, -4461)), 0, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0151 : BasePool := (.node gPool2p29_pool29_part_0149
    gPool2p29_pool29_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0152 : BasePool := (.leaf ⟨((-573, -5670, 1386), (1386,
    -1485, -5502), (5670, -210, 1485)), 0, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0153 : BasePool := (.leaf ⟨((-1827, 810, 5514), (-4986,
    2355,
    -1998), (-2490, -5310, -45)), 0, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0154 : BasePool := (.node gPool2p29_pool29_part_0152
    gPool2p29_pool29_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0155 : BasePool := (.node gPool2p29_pool29_part_0151
    gPool2p29_pool29_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0156 : BasePool := (.node gPool2p29_pool29_part_0148
    gPool2p29_pool29_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0157 : BasePool := (.node gPool2p29_pool29_part_0141
    gPool2p29_pool29_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0158 : BasePool := (.leaf ⟨((-2733,
    -4230, 3006), (-5094, 2835, -642), (-990, -2910, -4995)), 0, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0159 : BasePool := (.leaf ⟨((675, 3510,
    -4650), (3222, -4125, -2646), (-4854, -2250, -2403)), 0, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0160 : BasePool := (.node gPool2p29_pool29_part_0158
    gPool2p29_pool29_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0161 : BasePool := (.leaf ⟨((2019,
    5310, 1458), (-4590, 765, 3570), (3042, -2370, 4419)), 0, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0162 : BasePool := (.leaf ⟨((-4275, -450,
    3990), (-4014, 627, -4230), (-102, -5814, -765)), 0, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0163 : BasePool := (.node gPool2p29_pool29_part_0161
    gPool2p29_pool29_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0164 : BasePool := (.node gPool2p29_pool29_part_0160
    gPool2p29_pool29_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0165 : BasePool := (.leaf ⟨((-4199, 532, 4060), (-2380,
    4415, -3040), (-3332, -3824, -2945)), 1, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0166 : BasePool := (.leaf ⟨((1921, -128, -5540), (-1360,
    -5695, -340), (-5372, 1396, -1895)), 1, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0167 : BasePool := (.node gPool2p29_pool29_part_0165
    gPool2p29_pool29_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0168 : BasePool := (.leaf ⟨((3895, -704, -4328), (2560,
    5065, 1480), (3560, -2872, 3671)), 1, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0169 : BasePool := (.leaf ⟨((1705, 2728, -4904), (4840,
    1879, 2728), (2840, -4840, -1705)), 1, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0170 : BasePool := (.node gPool2p29_pool29_part_0168
    gPool2p29_pool29_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0171 : BasePool := (.node gPool2p29_pool29_part_0167
    gPool2p29_pool29_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0172 : BasePool := (.node gPool2p29_pool29_part_0164
    gPool2p29_pool29_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0173 : BasePool := (.leaf ⟨((3383, 3944, -2720), (-4456,
    1367, -3560), (-1760, 4120, 3785)), 2, 1,
    7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0174 : BasePool := (.leaf ⟨((863, -5800, -116), (5800,
    865,
    -100), (116, -100, 5863)), 2, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0175 : BasePool := (.node gPool2p29_pool29_part_0173
    gPool2p29_pool29_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0176 : BasePool := (.leaf ⟨((-1705, -5560, 760), (5176,
    -1865, -2032), (2168, 80, 5449)), 2, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0177 : BasePool := (.leaf ⟨((4735, -80, -3460), (1760,
    -4993, 2524), (-2980, -3076, -4007)), 2, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0178 : BasePool := (.node gPool2p29_pool29_part_0176
    gPool2p29_pool29_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0179 : BasePool := (.node gPool2p29_pool29_part_0175
    gPool2p29_pool29_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0180 : BasePool := (.leaf ⟨((-65, 2860, 5120), (1460,
    4967,
    -2756), (-5680, 1244, -767)), 2, 6, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0181 : BasePool := (.leaf ⟨((-5441, -2188, -80), (-1900,
    4825, -2740), (1088, -2516, -5185)), 3, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0182 : BasePool := (.node gPool2p29_pool29_part_0180
    gPool2p29_pool29_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0183 : BasePool := (.leaf ⟨((-1193, 5624, -1160), (2824,
    -457, -5120), (-5000, -1600, -2615)), 3, 4, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0184 : BasePool := (.leaf ⟨((1025, 5632, -1276), (4400,
    -1601, -3532), (-3740, -340, -4505)), 3, 6, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0185 : BasePool := (.node gPool2p29_pool29_part_0183
    gPool2p29_pool29_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0186 : BasePool := (.node gPool2p29_pool29_part_0182
    gPool2p29_pool29_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0187 : BasePool := (.node gPool2p29_pool29_part_0179
    gPool2p29_pool29_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0188 : BasePool := (.node gPool2p29_pool29_part_0172
    gPool2p29_pool29_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0189 : BasePool := (.node gPool2p29_pool29_part_0157
    gPool2p29_pool29_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0190 : BasePool := (.leaf ⟨((1683, -1530, -5406), (5610,
    765, 1530),
    (306, -5610, 1683)), 0, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0191 : BasePool := (.leaf ⟨((-833, 544, -5780), (-1360,
    -5695, -340), (-5644,
    1292, 935)), 1, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0192 : BasePool := (.node gPool2p29_pool29_part_0190
    gPool2p29_pool29_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0193 : BasePool := (.leaf ⟨((-1225, 3200, 4760), (5600,
    -385, 1700), (1240,
    4900, -2975)), 1, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0194 : BasePool := (.leaf ⟨((-2585, 3580, -3860), (4340,
    -985, -3820), (-2980,
    -4540, -2215)), 1, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0195 : BasePool := (.node gPool2p29_pool29_part_0193
    gPool2p29_pool29_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0196 : BasePool := (.node gPool2p29_pool29_part_0192
    gPool2p29_pool29_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0197 : BasePool := (.leaf ⟨((3425, -100, 4760), (-4700,
    865,
    3400),
    (-760, -5800, 425)), 1, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0198 : BasePool := (.leaf ⟨((4825, 1900, -2740), (-700,
    -4135, -4100), (-3260,
    3700, -3175)), 2, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0199 : BasePool := (.node gPool2p29_pool29_part_0197
    gPool2p29_pool29_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0200 : BasePool := (.leaf ⟨((-5185, -1580, 2240), (340,
    4385, 3880), (-2720,
    3560, -3785)), 3, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0201 : BasePool := (.leaf ⟨((1683, -1530, 5406), (5094,
    -1965, -2142), (2370, 5310,
    765)), 0, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0202 : BasePool := (.node gPool2p29_pool29_part_0200
    gPool2p29_pool29_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0203 : BasePool := (.node gPool2p29_pool29_part_0199
    gPool2p29_pool29_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0204 : BasePool := (.node gPool2p29_pool29_part_0196
    gPool2p29_pool29_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0205 : BasePool := (.leaf ⟨((-5633, 544, 1540), (-1456,
    833,
    -5620),
    (-740, -5780, -665)), 1, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0206 : BasePool := (.leaf ⟨((-1921, -1360, 5372), (4672,
    -3455, 796), (2980,
    4540, 2215)), 1, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0207 : BasePool := (.node gPool2p29_pool29_part_0205
    gPool2p29_pool29_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0208 : BasePool := (.leaf ⟨((-115, 3910, 4370), (5290,
    1955,
    -1610), (-2530,
    3910, -3565)), 3, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0209 : BasePool := (.leaf ⟨((765, -1530, 5610), (-5610,
    -1683, 306), (1530, -5406,
    -1683)), 0, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0210 : BasePool := (.node gPool2p29_pool29_part_0208
    gPool2p29_pool29_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0211 : BasePool := (.node gPool2p29_pool29_part_0207
    gPool2p29_pool29_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0212 : BasePool := (.leaf ⟨((765, 1530, -5610), (5610,
    -1683, 306), (-1530,
    -5406, -1683)), 0, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0213 : BasePool := (.leaf ⟨((2975, -3400, -3740), (-4760,
    -425, -3400), (1700, 4760,
    -2975)), 2, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0214 : BasePool := (.node gPool2p29_pool29_part_0212
    gPool2p29_pool29_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0215 : BasePool := (.leaf ⟨((-115, -1150, 5750), (3910,
    -4301, -782), (4370, 3818,
    851)), 1, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0216 : BasePool := (.leaf ⟨((4301, 3910, 782), (2530,
    -3565,
    3910), (3082, -2530, -4301)), 3,
    3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0217 : BasePool := (.node gPool2p29_pool29_part_0215
    gPool2p29_pool29_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0218 : BasePool := (.node gPool2p29_pool29_part_0214
    gPool2p29_pool29_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0219 : BasePool := (.node gPool2p29_pool29_part_0211
    gPool2p29_pool29_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0220 : BasePool := (.node gPool2p29_pool29_part_0204
    gPool2p29_pool29_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0221 : BasePool := (.leaf ⟨((989, 598, 5750), (-5198,
    -2461,
    1150),
    (2530, -5290, 115)), 3, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0222 : BasePool := (.leaf ⟨((115, 506, -5842), (-2530,
    -5267, -506), (-5290,
    2530, 115)), 4, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0223 : BasePool := (.node gPool2p29_pool29_part_0221
    gPool2p29_pool29_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0224 : BasePool := (.leaf ⟨((-1955, -782, 5474), (-5290,
    1955, -1610), (-1610,
    -5474, -1357)), 2, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0225 : BasePool := (.leaf ⟨((-1955, 4462, 3266), (3910,
    3565, -2530), (-3910, 1334,
    -4163)), 2, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0226 : BasePool := (.node gPool2p29_pool29_part_0224
    gPool2p29_pool29_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0227 : BasePool := (.node gPool2p29_pool29_part_0223
    gPool2p29_pool29_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0228 : BasePool := (.leaf ⟨((935, -3740, -4420), (-4420,
    2431, -2992),
    (3740, 3808, -2431)), 3, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0229 : BasePool := (.leaf ⟨((-2975, -476, 5032), (1700,
    -5593, 476), (4760,
    1700, 2975)), 1, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0230 : BasePool := (.node gPool2p29_pool29_part_0228
    gPool2p29_pool29_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0231 : BasePool := (.leaf ⟨((-935, -340, -5780), (-5780,
    -289, 952), (-340,
    5848, -289)), 3, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0232 : BasePool := (.leaf ⟨((-5287, -884, -2380), (-340,
    5695, -1360), (2516, -1088,
    -5185)), 3, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0233 : BasePool := (.node gPool2p29_pool29_part_0231
    gPool2p29_pool29_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0234 : BasePool := (.node gPool2p29_pool29_part_0230
    gPool2p29_pool29_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0235 : BasePool := (.node gPool2p29_pool29_part_0227
    gPool2p29_pool29_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0236 : BasePool := (.leaf ⟨((765, 3570, -4590), (4230,
    2835,
    2910), (3990, -3690, -2205)), 0, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0237 : BasePool := (.leaf ⟨((5695, 340, 1360), (884,
    -5287,
    -2380),
    (1088, 2516, -5185)), 1, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0238 : BasePool := (.node gPool2p29_pool29_part_0236
    gPool2p29_pool29_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0239 : BasePool := (.leaf ⟨((2975, -2788, -4216), (-3740,
    -4505, 340),
    (-3400, 2516, -4063)), 1, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0240 : BasePool := (.leaf ⟨((-4515, -3330, -1710), (630,
    1965, -5490),
    (3690, -4410, -1155)), 0, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0241 : BasePool := (.node gPool2p29_pool29_part_0239
    gPool2p29_pool29_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0242 : BasePool := (.node gPool2p29_pool29_part_0238
    gPool2p29_pool29_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0243 : BasePool := (.leaf ⟨((-3315, -4590, -1530), (810,
    -2355, 5310), (-4770, 2790, 1965)), 0, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0244 : BasePool := (.leaf ⟨((5325, 2250, 990), (-990,
    4125,
    -4050), (-2250, 3510, 4125)), 0, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0245 : BasePool := (.node gPool2p29_pool29_part_0243
    gPool2p29_pool29_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0246 : BasePool := (.leaf ⟨((-765, 1530, 5610), (2370,
    -5085,
    1710), (5310, 2490, 45)), 0, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0247 : BasePool := (.leaf ⟨((765, 1290, -5670), (4590,
    -3645, -210),
    (-3570, -4410, -1485)), 0, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0248 : BasePool := (.node gPool2p29_pool29_part_0246
    gPool2p29_pool29_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0249 : BasePool := (.node gPool2p29_pool29_part_0245
    gPool2p29_pool29_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0250 : BasePool := (.node gPool2p29_pool29_part_0242
    gPool2p29_pool29_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0251 : BasePool := (.node gPool2p29_pool29_part_0235
    gPool2p29_pool29_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0252 : BasePool := (.node gPool2p29_pool29_part_0220
    gPool2p29_pool29_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0253 : BasePool := (.node gPool2p29_pool29_part_0189
    gPool2p29_pool29_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0254 : BasePool := (.node gPool2p29_pool29_part_0126
    gPool2p29_pool29_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0255 : BasePool := (.leaf ⟨((1485, 3570, 4410), (-5670,
    765,
    1290), (210, -4590, 3645)), 0, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0256 : BasePool := (.leaf ⟨((5715, -990, 870), (1290,
    4995,
    -2790), (-270, 2910, 5085)), 0, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0257 : BasePool := (.node gPool2p29_pool29_part_0255
    gPool2p29_pool29_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0258 : BasePool := (.leaf ⟨((765, -1290, 5670), (-4590,
    -3645, -210), (3570, -4410, -1485)), 0, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0259 : BasePool := (.leaf ⟨((-535, -5680, -1360), (5360,
    65,
    -2380), (2320, -1460, 5185)), 1, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0260 : BasePool := (.node gPool2p29_pool29_part_0258
    gPool2p29_pool29_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0261 : BasePool := (.node gPool2p29_pool29_part_0257
    gPool2p29_pool29_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0262 : BasePool := (.leaf ⟨((2335, -3260, -4280), (-1220,
    -4865, 3040), (-5240, -320, -2615)), 1, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0263 : BasePool := (.leaf ⟨((665, -2140, 5420), (-5780,
    -935, 340), (740, -5380, -2215)), 1, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0264 : BasePool := (.node gPool2p29_pool29_part_0262
    gPool2p29_pool29_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0265 : BasePool := (.leaf ⟨((-1985, 2860, 4720), (5420,
    65,
    2240), (1040, 5120, -2665)), 1, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0266 : BasePool := (.leaf ⟨((2135, 1240, -5320), (2680,
    -5215, -140), (-4760, -2380, -2465)), 3, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0267 : BasePool := (.node gPool2p29_pool29_part_0265
    gPool2p29_pool29_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0268 : BasePool := (.node gPool2p29_pool29_part_0264
    gPool2p29_pool29_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0269 : BasePool := (.node gPool2p29_pool29_part_0261
    gPool2p29_pool29_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0270 : BasePool := (.leaf ⟨((935, 4420, 3740), (-4940,
    2585,
    -1820), (-3020, -2860, 4135)), 3, 0,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0271 : BasePool := (.leaf ⟨((4865, 2140, 2480), (2980,
    -4735, -1760), (1360, 2720, -5015)), 3, 0, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0272 : BasePool := (.node gPool2p29_pool29_part_0270
    gPool2p29_pool29_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0273 : BasePool := (.leaf ⟨((-2135, 5000, 2200), (2200,
    -1375, 5260), (5000, 2740, -1375)), 3, 0, 9,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0274 : BasePool := (.leaf ⟨((-4415, 80, -3860), (-560,
    -5815, 520), (-3820, 760, 4385)), 3, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0275 : BasePool := (.node gPool2p29_pool29_part_0273
    gPool2p29_pool29_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0276 : BasePool := (.node gPool2p29_pool29_part_0272
    gPool2p29_pool29_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0277 : BasePool := (.leaf ⟨((-765, 5610, 1530), (3990,
    1629,
    -3978), (-4230, 522, -4029)), 0, 5, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0278 : BasePool := (.leaf ⟨((-2835, -3690, -3570), (5130,
    -1869, -2142), (210, -4158, 4131)), 0, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0279 : BasePool := (.node gPool2p29_pool29_part_0277
    gPool2p29_pool29_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0280 : BasePool := (.leaf ⟨((-765, 102, -5814), (-3990,
    -4275, 450), (-4230, 4014, 627)), 0, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0281 : BasePool := (.leaf ⟨((-4125, 3222, 2646), (3510,
    675,
    4650), (2250, 4854, -2403)), 0, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0282 : BasePool := (.node gPool2p29_pool29_part_0280
    gPool2p29_pool29_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0283 : BasePool := (.node gPool2p29_pool29_part_0279
    gPool2p29_pool29_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0284 : BasePool := (.node gPool2p29_pool29_part_0276
    gPool2p29_pool29_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0285 : BasePool := (.node gPool2p29_pool29_part_0269
    gPool2p29_pool29_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0286 : BasePool := (.leaf ⟨((2205, -426, -5418), (-3990,
    3843, -1926), (3690, 4410,
    1155)), 0, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0287 : BasePool := (.leaf ⟨((1255, -4340, -3740), (5540,
    1895, -340), (1460, -3460,
    4505)), 1, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0288 : BasePool := (.node gPool2p29_pool29_part_0286
    gPool2p29_pool29_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0289 : BasePool := (.leaf ⟨((415, 1480, -5660), (5560,
    -1865, -80), (-1820, -5360,
    -1535)), 1, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0290 : BasePool := (.leaf ⟨((4735, -80, 3460), (-3440,
    535,
    4720), (-380, -5840, 385)), 1,
    0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0291 : BasePool := (.node gPool2p29_pool29_part_0289
    gPool2p29_pool29_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0292 : BasePool := (.node gPool2p29_pool29_part_0288
    gPool2p29_pool29_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0293 : BasePool := (.leaf ⟨((-4385, -2600, -2900),
    (-3400,
    425, 4760), (-1900, 5240,
    -1825)), 1, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0294 : BasePool := (.leaf ⟨((-1375, -2200, 5260), (-5000,
    -2135, -2200), (2740, -5000,
    -1375)), 2, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0295 : BasePool := (.node gPool2p29_pool29_part_0293
    gPool2p29_pool29_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0296 : BasePool := (.leaf ⟨((5705, 560, 1240), (-560,
    -3905,
    4340), (1240, -4340,
    -3745)), 2, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0297 : BasePool := (.leaf ⟨((-535, 5840, -80), (4720,
    385,
    -3460), (-3440, -380, -4735)),
    2, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0298 : BasePool := (.node gPool2p29_pool29_part_0296
    gPool2p29_pool29_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0299 : BasePool := (.node gPool2p29_pool29_part_0295
    gPool2p29_pool29_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0300 : BasePool := (.node gPool2p29_pool29_part_0292
    gPool2p29_pool29_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0301 : BasePool := (.leaf ⟨((-2585, -3860, -3580),
    (-2980,
    -2215, 4540),
    (-4340, 3820, -985)), 2, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0302 : BasePool := (.leaf ⟨((-2615, -320, 5240), (3040,
    -4865, 1220), (4280,
    3260, 2335)), 2, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0303 : BasePool := (.node gPool2p29_pool29_part_0301
    gPool2p29_pool29_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0304 : BasePool := (.leaf ⟨((-1535, -1820, 5360), (-5660,
    415, -1480), (80,
    -5560, -1865)), 2, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0305 : BasePool := (.leaf ⟨((-3785, -1760, -4120),
    (-4480,
    1535, 3460), (40, 5380,
    -2335)), 2, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0306 : BasePool := (.node gPool2p29_pool29_part_0304
    gPool2p29_pool29_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0307 : BasePool := (.node gPool2p29_pool29_part_0303
    gPool2p29_pool29_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0308 : BasePool := (.leaf ⟨((2335, -4120, 3460), (40,
    3785,
    4480),
    (-5380, -1760, 1535)), 3, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0309 : BasePool := (.leaf ⟨((-95, 4940, 3160), (4660,
    -1855,
    3040), (3560,
    2560, -3895)), 3, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0310 : BasePool := (.node gPool2p29_pool29_part_0308
    gPool2p29_pool29_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0311 : BasePool := (.leaf ⟨((-4825, -3260, -700), (2740,
    -3175, -4100),
    (1900, -3700, 4135)), 3, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0312 : BasePool := (.leaf ⟨((-985, -140, -5780), (1180,
    5735, -340), (5660,
    -1220, -935)), 4, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0313 : BasePool := (.node gPool2p29_pool29_part_0311
    gPool2p29_pool29_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0314 : BasePool := (.node gPool2p29_pool29_part_0310
    gPool2p29_pool29_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0315 : BasePool := (.node gPool2p29_pool29_part_0307
    gPool2p29_pool29_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0316 : BasePool := (.node gPool2p29_pool29_part_0300
    gPool2p29_pool29_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0317 : BasePool := (.node gPool2p29_pool29_part_0285
    gPool2p29_pool29_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0318 : BasePool := (.leaf ⟨((3145, -1360,
    4760), (-1040, -5695, -940), (4840, -340, -3295)), 4, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0319 : BasePool := (.leaf ⟨((1255, 4340, 3740),
    (-5540, 1895, -340), (-1460, -3460, 4505)), 4, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0320 : BasePool := (.node gPool2p29_pool29_part_0318
    gPool2p29_pool29_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0321 : BasePool := (.leaf ⟨((-1055, 3140,
    -4840), (-1540, -4895, -2840), (-5560, 760, 1705)), 4, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0322 : BasePool := (.leaf ⟨((-4265, -3640,
    -1720), (-1880, -415, 5540), (-3560, 4580, -865)), 4, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0323 : BasePool := (.node gPool2p29_pool29_part_0321
    gPool2p29_pool29_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0324 : BasePool := (.node gPool2p29_pool29_part_0320
    gPool2p29_pool29_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0325 : BasePool := (.leaf ⟨((385, 380, 5840), (-3460,
    4735,
    -80), (-4720, -3440, 535)), 4, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0326 : BasePool := (.leaf ⟨((-2975,
    -4900, -1240), (-1700, -385, 5600), (-4760, 3200, -1225)), 4, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0327 : BasePool := (.node gPool2p29_pool29_part_0325
    gPool2p29_pool29_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0328 : BasePool := (.leaf ⟨((-4515, -3690, -630), (1638,
    -2835, 4866), (-3366, 3570, 3213)), 0, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0329 : BasePool := (.leaf ⟨((-819, -3330, -4758), (-4590,
    3315, -1530), (3558, 3510, -3069)), 0, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0330 : BasePool := (.node gPool2p29_pool29_part_0328
    gPool2p29_pool29_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0331 : BasePool := (.node gPool2p29_pool29_part_0327
    gPool2p29_pool29_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0332 : BasePool := (.node gPool2p29_pool29_part_0324
    gPool2p29_pool29_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0333 : BasePool := (.leaf ⟨((3789, -2910, -3402), (-2370,
    -5085, 1710), (-3798, 270, -4461)), 0, 3,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0334 : BasePool := (.leaf ⟨((1965, -2790, -4770), (-1962,
    -5085, 2166), (-5166, 870, -2637)), 0, 3, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0335 : BasePool := (.node gPool2p29_pool29_part_0333
    gPool2p29_pool29_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0336 : BasePool := (.leaf ⟨((-2019, 3042, -4590), (-1458,
    4419, 3570), (5310, 2370, -765)), 0, 4, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0337 : BasePool := (.leaf ⟨((-4275, -450, -3990), (-4014,
    627, 4230), (102, 5814, -765)), 0, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0338 : BasePool := (.node gPool2p29_pool29_part_0336
    gPool2p29_pool29_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0339 : BasePool := (.node gPool2p29_pool29_part_0335
    gPool2p29_pool29_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0340 : BasePool := (.leaf ⟨((-2205, 3690, 3990), (-1926,
    -4557, 3150), (5082, -126, 2925)), 0, 4,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0341 : BasePool := (.leaf ⟨((765, -2142, -5406), (5310,
    -1965, 1530), (-2370, -5094, 1683)), 0, 5, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0342 : BasePool := (.node gPool2p29_pool29_part_0340
    gPool2p29_pool29_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0343 : BasePool := (.leaf ⟨((-765, -102, 5814), (3990,
    -4275, 450), (4230, 4014, 627)), 0, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0344 : BasePool := (.leaf ⟨((-2835, -210, -5130), (3570,
    4131, -2142), (3690, -4158, -1869)), 0, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0345 : BasePool := (.node gPool2p29_pool29_part_0343
    gPool2p29_pool29_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0346 : BasePool := (.node gPool2p29_pool29_part_0342
    gPool2p29_pool29_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0347 : BasePool := (.node gPool2p29_pool29_part_0339
    gPool2p29_pool29_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0348 : BasePool := (.node gPool2p29_pool29_part_0332
    gPool2p29_pool29_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0349 : BasePool := (.leaf ⟨((-675, 18, -5826), (5490,
    1965,
    -630), (1950, -5526,
    -243)), 0, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0350 : BasePool := (.leaf ⟨((-45, 4734, 3462), (5310,
    -1437,
    2034), (2490, 3150, -4275)),
    0, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0351 : BasePool := (.node gPool2p29_pool29_part_0349
    gPool2p29_pool29_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0352 : BasePool := (.leaf ⟨((-3315, 3330, -3510), (4590,
    819, -3558), (-1530, -4758,
    -3069)), 0, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0353 : BasePool := (.leaf ⟨((4275, 2922, 2754), (-2490,
    5085, -1530), (-3150, -54,
    4947)), 0, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0354 : BasePool := (.node gPool2p29_pool29_part_0352
    gPool2p29_pool29_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0355 : BasePool := (.node gPool2p29_pool29_part_0351
    gPool2p29_pool29_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0356 : BasePool := (.leaf ⟨((3315, 4590, 1530), (-4770,
    3411, 102), (-810,
    -1302, 5661)), 0, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0357 : BasePool := (.leaf ⟨((-1965, 1962, -5166), (2790,
    5085, 870), (4770, -2166,
    -2637)), 0, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0358 : BasePool := (.node gPool2p29_pool29_part_0356
    gPool2p29_pool29_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0359 : BasePool := (.leaf ⟨((-4995, -1458, -2706), (990,
    4125, -4050), (2910,
    -3906, -3267)), 0, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0360 : BasePool := (.leaf ⟨((-5665, -340, -1480), (980,
    -5185, -2560), (-1160,
    -2720, 5065)), 1, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0361 : BasePool := (.node gPool2p29_pool29_part_0359
    gPool2p29_pool29_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0362 : BasePool := (.node gPool2p29_pool29_part_0358
    gPool2p29_pool29_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0363 : BasePool := (.node gPool2p29_pool29_part_0355
    gPool2p29_pool29_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0364 : BasePool := (.leaf ⟨((1535, 1760, -5380), (-4480,
    3785, -40), (3460, 4120, 2335)), 1, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0365 : BasePool := (.leaf ⟨((-1055, -3140, 4840), (1540,
    -4895,
    -2840), (5560, 760, 1705)), 1, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0366 : BasePool := (.node gPool2p29_pool29_part_0364
    gPool2p29_pool29_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0367 : BasePool := (.leaf ⟨((1255, -5540, -1460), (-4340,
    -1895, 3460), (-3740, 340, -4505)), 1, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0368 : BasePool := (.leaf ⟨((-2135, 2200, -5000), (5000,
    -1375,
    -2740), (-2200, -5260, -1375)), 1, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0369 : BasePool := (.node gPool2p29_pool29_part_0367
    gPool2p29_pool29_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0370 : BasePool := (.node gPool2p29_pool29_part_0366
    gPool2p29_pool29_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0371 : BasePool := (.leaf ⟨((-1855, -3040, -4660),
    (-2560, -3895, 3560), (-4940, 3160, -95)), 1, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0372 : BasePool := (.leaf ⟨((65, -2860, 5120), (5420,
    1985, 1040), (-2240, 4720, 2665)), 1, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0373 : BasePool := (.node gPool2p29_pool29_part_0371
    gPool2p29_pool29_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0374 : BasePool := (.leaf ⟨((535, 4720, 3440), (-5840,
    385, 380), (80, -3460, 4735)), 2, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0375 : BasePool := (.leaf ⟨((-2135, 2200, 5000), (5000,
    -1375,
    2740), (2200, 5260, -1375)), 2, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0376 : BasePool := (.node gPool2p29_pool29_part_0374
    gPool2p29_pool29_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0377 : BasePool := (.node gPool2p29_pool29_part_0373
    gPool2p29_pool29_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0378 : BasePool := (.node gPool2p29_pool29_part_0370
    gPool2p29_pool29_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0379 : BasePool := (.node gPool2p29_pool29_part_0363
    gPool2p29_pool29_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0380 : BasePool := (.node gPool2p29_pool29_part_0348
    gPool2p29_pool29_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0381 : BasePool := (.node gPool2p29_pool29_part_0317
    gPool2p29_pool29_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0382 : BasePool := (.leaf ⟨((65, 5120, 2860), (-2240,
    2665,
    -4720), (-5420, -1040, 1985)), 2, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0383 : BasePool := (.leaf ⟨((2975, 3740, 3400), (-3740,
    -1025, 4400), (3400, -4400, 1865)), 2, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0384 : BasePool := (.node gPool2p29_pool29_part_0382
    gPool2p29_pool29_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0385 : BasePool := (.leaf ⟨((-1225, -5600, -1240), (3200,
    385, -4900), (4760, -1700, 2975)), 3, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0386 : BasePool := (.leaf ⟨((-5185, -980, -2560), (340,
    -5665, 1480), (-2720, 1160, 5065)), 3, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0387 : BasePool := (.node gPool2p29_pool29_part_0385
    gPool2p29_pool29_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0388 : BasePool := (.node gPool2p29_pool29_part_0384
    gPool2p29_pool29_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0389 : BasePool := (.leaf ⟨((-3895, 3040, 3160), (2560,
    -1855, 4940), (3560, 4660, -95)), 4, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0390 : BasePool := (.leaf ⟨((-1855, 3040, 4660), (2560,
    -3895, 3560), (4940, 3160, -95)), 4, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0391 : BasePool := (.node gPool2p29_pool29_part_0389
    gPool2p29_pool29_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0392 : BasePool := (.leaf ⟨((-3789, 2370, -3798), (2910,
    5085, 270), (3402, -1710, -4461)), 0, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0393 : BasePool := (.leaf ⟨((675, -3510, -4650), (-3222,
    -4125, 2646), (-4854, 2250, -2403)), 0, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0394 : BasePool := (.node gPool2p29_pool29_part_0392
    gPool2p29_pool29_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0395 : BasePool := (.node gPool2p29_pool29_part_0391
    gPool2p29_pool29_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0396 : BasePool := (.node gPool2p29_pool29_part_0388
    gPool2p29_pool29_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0397 : BasePool := (.leaf ⟨((-4461, -1710, -3402), (-270,
    -5085, 2910), (-3798, 2370, 3789)), 0, 3,
    13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0398 : BasePool := (.leaf ⟨((-1965, -3330, -4410),
    (-4014,
    4077, -1290), (3798, 2586, -3645)), 0, 4, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0399 : BasePool := (.node gPool2p29_pool29_part_0397
    gPool2p29_pool29_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0400 : BasePool := (.leaf ⟨((5571, 1722, 630), (-1722,
    4221,
    3690), (630, -3690, 4515)), 0, 4, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0401 : BasePool := (.leaf ⟨((3267, -2706, 4050), (-2910,
    -4995, -990), (3906, -1458, -4125)), 0, 4, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0402 : BasePool := (.node gPool2p29_pool29_part_0400
    gPool2p29_pool29_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0403 : BasePool := (.node gPool2p29_pool29_part_0399
    gPool2p29_pool29_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0404 : BasePool := (.leaf ⟨((-5661, -1302, -810), (102,
    -3411, 4770), (-1530, 4590, 3315)),
    0, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0405 : BasePool := (.leaf ⟨((-45, 2754, -5178), (1710,
    -4947, -2646), (-5610, -1530, -765)), 0, 5,
    3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0406 : BasePool := (.node gPool2p29_pool29_part_0404
    gPool2p29_pool29_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0407 : BasePool := (.leaf ⟨((-2835, 210, 5130), (-3570,
    4131, -2142), (-3690, -4158, -1869)), 0,
    5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0408 : BasePool := (.leaf ⟨((-1485, -210, 5670), (-210,
    5859, 162), (-5670, -162, -1491)), 0, 5, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0409 : BasePool := (.node gPool2p29_pool29_part_0407
    gPool2p29_pool29_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0410 : BasePool := (.node gPool2p29_pool29_part_0406
    gPool2p29_pool29_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0411 : BasePool := (.node gPool2p29_pool29_part_0403
    gPool2p29_pool29_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0412 : BasePool := (.node gPool2p29_pool29_part_0396
    gPool2p29_pool29_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0413 : BasePool := (.leaf ⟨((-1485, 210, -5670), (210,
    5859,
    162), (5670,
    -162, -1491)), 0, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0414 : BasePool := (.leaf ⟨((2205, -558, -5406), (4590,
    3315, 1530), (2910, -4806,
    1683)), 0, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0415 : BasePool := (.node gPool2p29_pool29_part_0413
    gPool2p29_pool29_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0416 : BasePool := (.leaf ⟨((-1965, 1530, 5310), (-630,
    -5661, 1398), (5490, -102,
    2061)), 0, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0417 : BasePool := (.leaf ⟨((1485, 3570, -4410), (3570,
    -4131, -2142), (-4410, -2142,
    -3219)), 0, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0418 : BasePool := (.node gPool2p29_pool29_part_0416
    gPool2p29_pool29_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0419 : BasePool := (.node gPool2p29_pool29_part_0415
    gPool2p29_pool29_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0420 : BasePool := (.leaf ⟨((-5085, -2166, -1962), (870,
    2637, -5166),
    (2790, -4770, -1965)), 0, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0421 : BasePool := (.leaf ⟨((-45, -5742, -1194), (1710,
    -1155, 5490),
    (-5610, -306, 1683)), 0, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0422 : BasePool := (.node gPool2p29_pool29_part_0420
    gPool2p29_pool29_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0423 : BasePool := (.leaf ⟨((-675, -18, -5826), (-5490,
    1965, 630),
    (1950, 5526, -243)), 0, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0424 : BasePool := (.leaf ⟨((-45, 5514, 1998), (2490,
    1827,
    -4986), (-5310,
    810, -2355)), 0, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0425 : BasePool := (.node gPool2p29_pool29_part_0423
    gPool2p29_pool29_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0426 : BasePool := (.node gPool2p29_pool29_part_0422
    gPool2p29_pool29_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0427 : BasePool := (.node gPool2p29_pool29_part_0419
    gPool2p29_pool29_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0428 : BasePool := (.leaf ⟨((-765, 3762, 4434), (4590,
    -2355, 2790), (3570, 3834, -2637)), 0, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0429 : BasePool := (.leaf ⟨((2975, 3740, 3400), (-740,
    4225,
    -4000), (-5000, 1600, 2615)), 2, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0430 : BasePool := (.node gPool2p29_pool29_part_0428
    gPool2p29_pool29_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0431 : BasePool := (.leaf ⟨((-3145, -4840, -1040), (4760,
    -3295, 940), (-1360, -340, 5695)), 2, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0432 : BasePool := (.leaf ⟨((5185, 2740, 80), (-2380,
    4415,
    3040), (1360, -2720, 5015)), 2, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0433 : BasePool := (.node gPool2p29_pool29_part_0431
    gPool2p29_pool29_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0434 : BasePool := (.node gPool2p29_pool29_part_0430
    gPool2p29_pool29_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0435 : BasePool := (.leaf ⟨((1255, 5540, 1460),
    (4340, -1895, 3460), (3740, 340, -4505)), 4, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0436 : BasePool := (.leaf ⟨((765, 1530, -5610), (2826,
    -5043, -990), (-5082, -2574, -1395)), 0, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0437 : BasePool := (.node gPool2p29_pool29_part_0435
    gPool2p29_pool29_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0438 : BasePool := (.leaf ⟨((-3213, 1734, 4590),
    (1290, -4995, 2790), (4734, 2538, 2355)), 0, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0439 : BasePool := (.leaf ⟨((1485, -3570, 4410), (-3570,
    -4131, -2142), (4410, -2142, -3219)), 0, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0440 : BasePool := (.node gPool2p29_pool29_part_0438
    gPool2p29_pool29_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0441 : BasePool := (.node gPool2p29_pool29_part_0437
    gPool2p29_pool29_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0442 : BasePool := (.node gPool2p29_pool29_part_0434
    gPool2p29_pool29_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0443 : BasePool := (.node gPool2p29_pool29_part_0427
    gPool2p29_pool29_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0444 : BasePool := (.node gPool2p29_pool29_part_0412
    gPool2p29_pool29_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0445 : BasePool := (.leaf ⟨((-45, 5742, 1194), (-1710,
    -1155, 5490), (5610, -306, 1683)), 0, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0446 : BasePool := (.leaf ⟨((1155, -1926, 5418), (4410,
    3843, 426), (-3690, 3990, 2205)), 0, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0447 : BasePool := (.node gPool2p29_pool29_part_0445
    gPool2p29_pool29_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0448 : BasePool := (.leaf ⟨((-4249, -2380, -3268),
    (-2732,
    5185, -224), (2980, 1360, -4865)), 1, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0449 : BasePool := (.leaf ⟨((-1367, 4120, -3944), (3560,
    3785, 2720), (4456, -1760, -3383)), 1, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0450 : BasePool := (.node gPool2p29_pool29_part_0448
    gPool2p29_pool29_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0451 : BasePool := (.node gPool2p29_pool29_part_0447
    gPool2p29_pool29_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0452 : BasePool := (.leaf ⟨((439, -80, 5848), (752,
    -5815,
    -136), (5800, 760, -425)), 1, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0453 : BasePool := (.leaf ⟨((-2777, 4900, 1636), (-3460,
    -385, -4720), (-3836, -3200, 3073)), 1, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0454 : BasePool := (.node gPool2p29_pool29_part_0452
    gPool2p29_pool29_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0455 : BasePool := (.leaf ⟨((1319, -4660, 3308), (-5492,
    -95, 2056), (-1580, -3560, -4385)), 1, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0456 : BasePool := (.leaf ⟨((-3521, 4180, 2128), (-3572,
    -665, -4604), (-3040, -4060, 2945)), 1, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0457 : BasePool := (.node gPool2p29_pool29_part_0455
    gPool2p29_pool29_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0458 : BasePool := (.node gPool2p29_pool29_part_0454
    gPool2p29_pool29_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0459 : BasePool := (.node gPool2p29_pool29_part_0451
    gPool2p29_pool29_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0460 : BasePool := (.leaf ⟨((5695, 1360, 340), (-544,
    3455,
    -4708), (-1292, 4540, 3481)), 1, 3, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0461 : BasePool := (.leaf ⟨((-4249, -3268, -2380), (2980,
    -4865, 1360), (-2732, -224, 5185)), 1, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0462 : BasePool := (.node gPool2p29_pool29_part_0460
    gPool2p29_pool29_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0463 : BasePool := (.leaf ⟨((-1975, -2800, 4760), (-5488,
    1559, -1360), (-616, -4912, -3145)), 1, 4, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0464 : BasePool := (.leaf ⟨((4777, 3064, 1480), (-136,
    -2377, 5360), (3400, -4400, -1865)), 1, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0465 : BasePool := (.node gPool2p29_pool29_part_0463
    gPool2p29_pool29_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0466 : BasePool := (.node gPool2p29_pool29_part_0462
    gPool2p29_pool29_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0467 : BasePool := (.leaf ⟨((2975, 5000, 740), (-952,
    -289,
    5780), (4964, -3052, 665)), 1, 4, 17,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0468 : BasePool := (.leaf ⟨((-5185, -1360, -2380),
    (-2240,
    -833, 5356), (-1580, 5644, 217)), 1, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0469 : BasePool := (.node gPool2p29_pool29_part_0467
    gPool2p29_pool29_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0470 : BasePool := (.leaf ⟨((3785, 1064, 4352), (40,
    -5705,
    1360), (4480, -848, -3689)), 1, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0471 : BasePool := (.leaf ⟨((1535, -4672, -3196), (80,
    3329,
    -4828), (5660, 1220, 935)), 1, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0472 : BasePool := (.node gPool2p29_pool29_part_0470
    gPool2p29_pool29_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0473 : BasePool := (.node gPool2p29_pool29_part_0469
    gPool2p29_pool29_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0474 : BasePool := (.node gPool2p29_pool29_part_0466
    gPool2p29_pool29_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0475 : BasePool := (.node gPool2p29_pool29_part_0459
    gPool2p29_pool29_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0476 : BasePool := (.leaf ⟨((2135, -1240, -5320), (2200,
    -5033, 2056), (-5000, -2744,
    -1367)), 1, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0477 : BasePool := (.leaf ⟨((385, -3200, 4900), (-2000,
    4543, 3124), (-5500, -1876, -793)),
    1, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0478 : BasePool := (.node gPool2p29_pool29_part_0476
    gPool2p29_pool29_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0479 : BasePool := (.leaf ⟨((3935, 4340, -280), (-4340,
    3943, 124), (280, 124, 5857)), 1,
    5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0480 : BasePool := (.leaf ⟨((935, -340, 5780), (5260,
    2497,
    -704), (-2420, 5296, 703)), 1, 5, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0481 : BasePool := (.node gPool2p29_pool29_part_0479
    gPool2p29_pool29_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0482 : BasePool := (.node gPool2p29_pool29_part_0478
    gPool2p29_pool29_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0483 : BasePool := (.leaf ⟨((-5185, 2144, -1708), (1360,
    5185, 2380), (2380, 1708, -5081)),
    1, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0484 : BasePool := (.leaf ⟨((-2975, 952, -4964), (3400,
    4639, -1148), (3740, -3460, -2905)), 1, 5,
    17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0485 : BasePool := (.node gPool2p29_pool29_part_0483
    gPool2p29_pool29_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0486 : BasePool := (.leaf ⟨((2615, 2936, 4352), (-1160,
    5065, -2720), (-5120, 352, 2839)), 1, 6,
    1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0487 : BasePool := (.leaf ⟨((-4385, 1900, 3400), (-340,
    -5287, 2516), (3880, 1684, 4063)), 1, 6, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0488 : BasePool := (.node gPool2p29_pool29_part_0486
    gPool2p29_pool29_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0489 : BasePool := (.node gPool2p29_pool29_part_0485
    gPool2p29_pool29_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0490 : BasePool := (.node gPool2p29_pool29_part_0482
    gPool2p29_pool29_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0491 : BasePool := (.leaf ⟨((385, -5600, -1700), (-2000,
    -1727, 5236), (-5500, 236,
    -2023)), 1, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0492 : BasePool := (.leaf ⟨((4135, -1820, -3740), (700,
    5503, -1904), (4100, 896, 4097)),
    1, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0493 : BasePool := (.node gPool2p29_pool29_part_0491
    gPool2p29_pool29_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0494 : BasePool := (.leaf ⟨((3415, 3976, 2632), (-3640,
    4265, -1720), (-3080, -632, 4951)),
    1, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0495 : BasePool := (.leaf ⟨((865, 100, 5800), (-5540,
    1753,
    796), (-1720, -5596, 353)), 1, 6, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0496 : BasePool := (.node gPool2p29_pool29_part_0494
    gPool2p29_pool29_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0497 : BasePool := (.node gPool2p29_pool29_part_0493
    gPool2p29_pool29_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0498 : BasePool := (.leaf ⟨((4135, 1900, 3700), (-2860,
    5087, 584), (-3020, -2216, 4513)),
    1, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0499 : BasePool := (.leaf ⟨((2215, 4540, 2980), (-5380,
    2273, 536), (-740, -2936, 5023)), 1, 6, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0500 : BasePool := (.node gPool2p29_pool29_part_0498
    gPool2p29_pool29_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0501 : BasePool := (.leaf ⟨((-5705, -1328, -296), (560,
    -1129, -5728), (1240, -5600, 1225)), 1, 6,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0502 : BasePool := (.leaf ⟨((2023, 5236, 1700), (-236,
    -1727, 5600), (5500, -2000, -385)), 2, 4, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0503 : BasePool := (.node gPool2p29_pool29_part_0501
    gPool2p29_pool29_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0504 : BasePool := (.node gPool2p29_pool29_part_0500
    gPool2p29_pool29_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0505 : BasePool := (.node gPool2p29_pool29_part_0497
    gPool2p29_pool29_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0506 : BasePool := (.node gPool2p29_pool29_part_0490
    gPool2p29_pool29_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0507 : BasePool := (.node gPool2p29_pool29_part_0475
    gPool2p29_pool29_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0508 : BasePool := (.node gPool2p29_pool29_part_0444
    gPool2p29_pool29_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0509 : BasePool := (.node gPool2p29_pool29_part_0381
    gPool2p29_pool29_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p29_pool29_part_0510 : BasePool := (.node gPool2p29_pool29_part_0254
    gPool2p29_pool29_part_0509)

/-- Generated certificate root. -/
noncomputable def pool29 : BasePool := gPool2p29_pool29_part_0510

theorem pool29_ok : poolValid 17 23 dirs17 dirs23 pool29 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
