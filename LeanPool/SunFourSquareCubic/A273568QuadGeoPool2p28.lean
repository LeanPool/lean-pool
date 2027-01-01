/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p28 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool28` for the quad geo pool2p28 case. -/
noncomputable abbrev gPool2p28_pool28_part_0000 : BasePool := (.leaf ⟨((-5215, -2680, 140), (2648,
    -5089, 1220), (-436, 1148, 5735)), 1, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0001 : BasePool := (.leaf ⟨((-415, -2212, -5416), (1820,
    -5209,
    1988), (-5560, -1540, 1055)), 1, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0002 : BasePool := (.node gPool2p28_pool28_part_0000
    gPool2p28_pool28_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0003 : BasePool := (.leaf ⟨((4735, 2980, -1760), (-3460,
    4007, -2524), (-80, 3076, 4993)), 1, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0004 : BasePool := (.leaf ⟨((2839, 352, 5120), (2720,
    -5065,
    -1160), (4352, 2936, -2615)), 2, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0005 : BasePool := (.node gPool2p28_pool28_part_0003
    gPool2p28_pool28_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0006 : BasePool := (.node gPool2p28_pool28_part_0002
    gPool2p28_pool28_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0007 : BasePool := (.leaf ⟨((4841, 2720, 1888),
    (1888, -5015, 2384), (2720, -1360, -5015)), 2, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0008 : BasePool := (.leaf ⟨((3545, -340, 4660), (884,
    -5695, -1088), (4588, 1360, -3391)), 2, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0009 : BasePool := (.node gPool2p28_pool28_part_0007
    gPool2p28_pool28_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0010 : BasePool := (.leaf ⟨((-2527, -2680, 4564),
    (-1160, 5215, 2420), (-5164, 140, -2777)), 2, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0011 : BasePool := (.leaf ⟨((-1055, -3560, -4540),
    (-5464, -865, 1948), (-1852, 4580, -3161)), 2, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0012 : BasePool := (.node gPool2p28_pool28_part_0010
    gPool2p28_pool28_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0013 : BasePool := (.node gPool2p28_pool28_part_0009
    gPool2p28_pool28_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0014 : BasePool := (.node gPool2p28_pool28_part_0006
    gPool2p28_pool28_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0015 : BasePool := (.leaf ⟨((-1447, 4700, 3196), (4700,
    -865, 3400), (3196, 3400, -3553)), 2, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0016 : BasePool := (.leaf ⟨((3097,
    -3820, 3196), (-1900, -4385, -3400), (4604, 760, -3553)), 3, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0017 : BasePool := (.node gPool2p28_pool28_part_0015
    gPool2p28_pool28_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0018 : BasePool := (.leaf ⟨((4223, 1360, 3836), (-2560,
    5185, 980), (-3164, -2380, 4327)), 3, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0019 : BasePool := (.leaf ⟨((311,
    -320, -5848), (-5248, -2615, -136), (-2600, 5240, -425)), 3, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0020 : BasePool := (.node gPool2p28_pool28_part_0018
    gPool2p28_pool28_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0021 : BasePool := (.node gPool2p28_pool28_part_0017
    gPool2p28_pool28_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0022 : BasePool := (.leaf ⟨((-745, 4960, -3040), (-2144,
    2615, 4792), (5408, 1720, 1481)), 3, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0023 : BasePool := (.leaf ⟨((-1025, 4400, -3740), (-352,
    -3839, -4420), (-5764, -548, 935)), 3, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0024 : BasePool := (.node gPool2p28_pool28_part_0022
    gPool2p28_pool28_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0025 : BasePool := (.leaf ⟨((3145, -1360, -4760), (2992,
    5015, 544), (3944, -2720, 3383)), 3, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0026 : BasePool := (.leaf ⟨((-5015, 1360, 2720), (80,
    5303,
    -2504), (-3040, -2104, -4553)), 2, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0027 : BasePool := (.node gPool2p28_pool28_part_0025
    gPool2p28_pool28_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0028 : BasePool := (.node gPool2p28_pool28_part_0024
    gPool2p28_pool28_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0029 : BasePool := (.node gPool2p28_pool28_part_0021
    gPool2p28_pool28_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0030 : BasePool := (.node gPool2p28_pool28_part_0014
    gPool2p28_pool28_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0031 : BasePool := (.leaf ⟨((-5593, -380, 1724), (1700,
    385,
    5600), (-476, 5840, -257)), 3,
    3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0032 : BasePool := (.leaf ⟨((-4063, 3820, -1816), (340,
    -2215, -5420), (-4216, -3860, 1313)), 3, 3,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0033 : BasePool := (.node gPool2p28_pool28_part_0031
    gPool2p28_pool28_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0034 : BasePool := (.leaf ⟨((3239, -4700, -1348), (-3748,
    -3425, 2936), (-3140, -760, -4895)),
    3, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0035 : BasePool := (.leaf ⟨((-4131, 2142, 3570), (2142,
    -3219, 4410), (3570, 4410, 1485)), 0, 1,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0036 : BasePool := (.node gPool2p28_pool28_part_0034
    gPool2p28_pool28_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0037 : BasePool := (.node gPool2p28_pool28_part_0033
    gPool2p28_pool28_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0038 : BasePool := (.leaf ⟨((4825, -2516, -2188), (2740,
    5185, 80), (1900, -1088, 5441)),
    2, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0039 : BasePool := (.leaf ⟨((1955, 1610, -5290), (-3910,
    -3565, -2530), (-3910, 4370, -115)), 1, 0,
    18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0040 : BasePool := (.node gPool2p28_pool28_part_0038
    gPool2p28_pool28_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0041 : BasePool := (.leaf ⟨((-5015, 1360, -2720), (-2992,
    -3145, 3944), (-544, 4760, 3383)), 1,
    2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0042 : BasePool := (.leaf ⟨((2137, -4916, 2380), (3316,
    -863, -4760), (4340, 3080, 2465)), 1, 4, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0043 : BasePool := (.node gPool2p28_pool28_part_0041
    gPool2p28_pool28_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0044 : BasePool := (.node gPool2p28_pool28_part_0040
    gPool2p28_pool28_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0045 : BasePool := (.node gPool2p28_pool28_part_0037
    gPool2p28_pool28_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0046 : BasePool := (.leaf ⟨((5287, -340, -2516), (340,
    -5665, 1480), (-2516, -1480,
    -5087)), 3, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0047 : BasePool := (.leaf ⟨((-5441, 1088, 1900), (80,
    5185,
    -2740), (-2188, -2516,
    -4825)), 3, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0048 : BasePool := (.node gPool2p28_pool28_part_0046
    gPool2p28_pool28_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0049 : BasePool := (.leaf ⟨((4301, 3910, 782), (-1150,
    115,
    5750), (3818, -4370,
    851)), 3, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0050 : BasePool := (.leaf ⟨((-2461, 5198, -1150), (-598,
    989, 5750), (5290, 2530, 115)), 1,
    4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0051 : BasePool := (.node gPool2p28_pool28_part_0049
    gPool2p28_pool28_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0052 : BasePool := (.node gPool2p28_pool28_part_0048
    gPool2p28_pool28_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0053 : BasePool := (.leaf ⟨((-2975, 3400, -3740), (-1496,
    3553, 4420), (4828, 3196,
    -935)), 1, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0054 : BasePool := (.leaf ⟨((289, -5848, 340), (952,
    -289,
    -5780), (5780, 340, 935)), 3, 1,
    0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0055 : BasePool := (.node gPool2p28_pool28_part_0053
    gPool2p28_pool28_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0056 : BasePool := (.leaf ⟨((-2205, 3990, -3690), (-4590,
    765, 3570), (2910, 4230, 2835)), 0, 0,
    13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0057 : BasePool := (.leaf ⟨((-415, -3640, -4580), (-1880,
    -4265, 3560), (-5540, 1720, -865)), 2, 0, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0058 : BasePool := (.node gPool2p28_pool28_part_0056
    gPool2p28_pool28_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0059 : BasePool := (.node gPool2p28_pool28_part_0055
    gPool2p28_pool28_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0060 : BasePool := (.node gPool2p28_pool28_part_0052
    gPool2p28_pool28_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0061 : BasePool := (.node gPool2p28_pool28_part_0045
    gPool2p28_pool28_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0062 : BasePool := (.node gPool2p28_pool28_part_0030
    gPool2p28_pool28_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0063 : BasePool := (.leaf ⟨((2905, 4660, 2060), (-3460,
    3545,
    -3140), (-3740, 340, 4505)), 2, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0064 : BasePool := (.leaf ⟨((-385, -5600, 1700), (-3200,
    -1225,
    -4760), (4900, -1240, -2975)), 3, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0065 : BasePool := (.node gPool2p28_pool28_part_0063
    gPool2p28_pool28_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0066 : BasePool := (.leaf ⟨((65, -2240, 5420), (-5120,
    -2665, -1040), (2860, -4720, -1985)), 3, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0067 : BasePool := (.leaf ⟨((-3175, -3260, -3700),
    (-2740,
    4825, -1900), (4100, 700, -4135)), 3, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0068 : BasePool := (.node gPool2p28_pool28_part_0066
    gPool2p28_pool28_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0069 : BasePool := (.node gPool2p28_pool28_part_0065
    gPool2p28_pool28_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0070 : BasePool := (.leaf ⟨((-5695, -1360,
    -340), (1360, -5705, 40), (-340, -40, 5855)), 1, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0071 : BasePool := (.leaf ⟨((4225, 1600, -3740),
    (-4000, 2615, -3400), (740, 5000, 2975)), 1, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0072 : BasePool := (.node gPool2p28_pool28_part_0070
    gPool2p28_pool28_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0073 : BasePool := (.leaf ⟨((1855, 2560, -4940),
    (3040, 3895, 3160), (4660, -3560, -95)), 1, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0074 : BasePool := (.leaf ⟨((4135, 2860, -3020), (1820,
    2585, 4940), (3740, -4420, 935)), 1, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0075 : BasePool := (.node gPool2p28_pool28_part_0073
    gPool2p28_pool28_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0076 : BasePool := (.node gPool2p28_pool28_part_0072
    gPool2p28_pool28_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0077 : BasePool := (.node gPool2p28_pool28_part_0069
    gPool2p28_pool28_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0078 : BasePool := (.leaf ⟨((5785, 940,
    220), (-220, 2585, -5260), (-940, 5180, 2585)), 1, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0079 : BasePool := (.leaf ⟨((-535, 5840, 80),
    (4720, 385, 3460), (3440, 380, -4735)), 1, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0080 : BasePool := (.node gPool2p28_pool28_part_0078
    gPool2p28_pool28_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0081 : BasePool := (.leaf ⟨((65, 5120, -2860),
    (-2240, 2665, 4720), (5420, 1040, 1985)), 1, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0082 : BasePool := (.leaf ⟨((-1485, 4410, 3570), (-4662,
    1155, -3366), (-3234, -3690, 3213)), 0, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0083 : BasePool := (.node gPool2p28_pool28_part_0081
    gPool2p28_pool28_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0084 : BasePool := (.node gPool2p28_pool28_part_0080
    gPool2p28_pool28_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0085 : BasePool := (.leaf ⟨((-3651, 4590,
    -18), (-990, -765, 5730), (4482, 3570, 1251)), 0, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0086 : BasePool := (.leaf ⟨((-2349, -3330, 4218),
    (-3330, 4515, 1710), (-4218, -1710, -3699)), 0, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0087 : BasePool := (.node gPool2p28_pool28_part_0085
    gPool2p28_pool28_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0088 : BasePool := (.leaf ⟨((-1965, -1530,
    5310), (5094, 1683, 2370), (-2142, 5406, 765)), 0, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0089 : BasePool := (.leaf ⟨((-1965, -5490, -630),
    (5310, -2061, 1398), (-1530, -102, 5661)), 0, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0090 : BasePool := (.node gPool2p28_pool28_part_0088
    gPool2p28_pool28_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0091 : BasePool := (.node gPool2p28_pool28_part_0087
    gPool2p28_pool28_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0092 : BasePool := (.node gPool2p28_pool28_part_0084
    gPool2p28_pool28_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0093 : BasePool := (.node gPool2p28_pool28_part_0077
    gPool2p28_pool28_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0094 : BasePool := (.leaf ⟨((2335, 4120, 3460), (-40,
    3785,
    -4480), (-5380, 1760, 1535)), 1, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0095 : BasePool := (.leaf ⟨((4221,
    3978, 870), (3222, -4029, 2790), (2490, -1530, -5085)), 0, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0096 : BasePool := (.node gPool2p28_pool28_part_0094
    gPool2p28_pool28_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0097 : BasePool := (.leaf ⟨((1395,
    5610, 990), (3894, -1683, 4050), (4158, -306, -4125)), 0, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0098 : BasePool := (.leaf ⟨((2835, -3570,
    3690), (4866, 3213, -630), (-1638, 3366, 4515)), 0, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0099 : BasePool := (.node gPool2p28_pool28_part_0097
    gPool2p28_pool28_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0100 : BasePool := (.node gPool2p28_pool28_part_0096
    gPool2p28_pool28_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0101 : BasePool := (.leaf ⟨((4029,
    3222, -2790), (3978, -4221, 870), (-1530, -2490, -5085)), 0, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0102 : BasePool := (.leaf ⟨((1485, -210,
    -5670), (5502, 1485, 1386), (1386, -5670, 573)), 0, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0103 : BasePool := (.node gPool2p28_pool28_part_0101
    gPool2p28_pool28_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0104 : BasePool := (.leaf ⟨((3843, -3990,
    1926), (-426, 2205, 5418), (-4410, -3690, 1155)), 0, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0105 : BasePool := (.leaf ⟨((-1683, -5610, -306),
    (1194, -45, -5742), (5490, -1710, 1155)), 0, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0106 : BasePool := (.node gPool2p28_pool28_part_0104
    gPool2p28_pool28_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0107 : BasePool := (.node gPool2p28_pool28_part_0103
    gPool2p28_pool28_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0108 : BasePool := (.node gPool2p28_pool28_part_0100
    gPool2p28_pool28_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0109 : BasePool := (.leaf ⟨((-45,
    -5310, -2490), (1998, -2355, 4986), (-5514, -810, 1827)), 0, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0110 : BasePool := (.leaf ⟨((-1683,
    -2370, 5094), (5406, 765, 2142), (-1530, 5310, 1965)), 0, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0111 : BasePool := (.node gPool2p28_pool28_part_0109
    gPool2p28_pool28_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0112 : BasePool := (.leaf ⟨((-333,
    -1206, 5730), (-2250, 5325, 990), (-5406, -2142, -765)), 0, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0113 : BasePool := (.leaf ⟨((3651, 4482,
    -990), (-18, -1251, -5730), (-4590, 3570, -765)), 0, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0114 : BasePool := (.node gPool2p28_pool28_part_0112
    gPool2p28_pool28_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0115 : BasePool := (.node gPool2p28_pool28_part_0111
    gPool2p28_pool28_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0116 : BasePool := (.leaf ⟨((-1485, -1386, 5502), (5670,
    -573, 1386), (210, 5670, 1485)), 0, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0117 : BasePool := (.leaf ⟨((2355,
    -3834, 3762), (2790, -2637, -4434), (4590, 3570, 765)), 0, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0118 : BasePool := (.node gPool2p28_pool28_part_0116
    gPool2p28_pool28_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0119 : BasePool := (.leaf ⟨((-3213, 3366, -3570), (630,
    4515, 3690), (4866, 1638, -2835)), 0, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0120 : BasePool := (.leaf ⟨((-333,
    -2250, 5406), (1206, -5325, -2142), (5730, 990, 765)), 0, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0121 : BasePool := (.node gPool2p28_pool28_part_0119
    gPool2p28_pool28_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0122 : BasePool := (.node gPool2p28_pool28_part_0118
    gPool2p28_pool28_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0123 : BasePool := (.node gPool2p28_pool28_part_0115
    gPool2p28_pool28_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0124 : BasePool := (.node gPool2p28_pool28_part_0108
    gPool2p28_pool28_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0125 : BasePool := (.node gPool2p28_pool28_part_0093
    gPool2p28_pool28_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0126 : BasePool := (.node gPool2p28_pool28_part_0062
    gPool2p28_pool28_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0127 : BasePool := (.leaf ⟨((-765, -990, 5730), (-2142,
    -5325, -1206), (5406, -2250,
    333)), 0, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0128 : BasePool := (.leaf ⟨((-1827, -2490, 4986), (-5514,
    45, -1998), (810, -5310, -2355)),
    0, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0129 : BasePool := (.node gPool2p28_pool28_part_0127
    gPool2p28_pool28_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0130 : BasePool := (.leaf ⟨((-765, 2370, -5310), (5406,
    -1683, -1530), (-2142, -5094,
    -1965)), 0, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0131 : BasePool := (.leaf ⟨((2835, -4230, 2910), (-810,
    -3651, -4518), (5070, 1782,
    -2349)), 0, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0132 : BasePool := (.node gPool2p28_pool28_part_0130
    gPool2p28_pool28_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0133 : BasePool := (.node gPool2p28_pool28_part_0129
    gPool2p28_pool28_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0134 : BasePool := (.leaf ⟨((2205, 5418, -426), (3690,
    -1155, 4410),
    (3990, -1926, -3843)), 0, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0135 : BasePool := (.leaf ⟨((-3315, -4806, 558), (-1530,
    1683, 5406),
    (-4590, 2910, -2205)), 0, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0136 : BasePool := (.node gPool2p28_pool28_part_0134
    gPool2p28_pool28_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0137 : BasePool := (.leaf ⟨((3481, 4708, 340), (4540,
    -3455,
    1360),
    (1292, -544, -5695)), 1, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0138 : BasePool := (.leaf ⟨((-289, -952, 5780), (5000,
    2975,
    740), (-3052,
    4964, 665)), 1, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0139 : BasePool := (.node gPool2p28_pool28_part_0137
    gPool2p28_pool28_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0140 : BasePool := (.node gPool2p28_pool28_part_0136
    gPool2p28_pool28_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0141 : BasePool := (.node gPool2p28_pool28_part_0133
    gPool2p28_pool28_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0142 : BasePool := (.leaf ⟨((3689, 4352, -1360), (3200,
    -1225,
    4760), (3248, -3736, -3145)), 1, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0143 : BasePool := (.leaf ⟨((-1631, 4492, 3400), (-4340,
    1255, -3740),
    (-3592, -3556, 2975)), 1, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0144 : BasePool := (.node gPool2p28_pool28_part_0142
    gPool2p28_pool28_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0145 : BasePool := (.leaf ⟨((2377, 1936, -5000), (-1136,
    5527,
    1600), (5240, 320, 2615)), 1, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0146 : BasePool := (.leaf ⟨((-1313, 1816, -5420), (4216,
    4063, 340),
    (3860, -3820, -2215)), 1, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0147 : BasePool := (.node gPool2p28_pool28_part_0145
    gPool2p28_pool28_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0148 : BasePool := (.node gPool2p28_pool28_part_0144
    gPool2p28_pool28_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0149 : BasePool := (.leaf ⟨((-2201, -4868, -2420), (1060,
    -2945, 4960), (-5332, 1424, 1985)), 1, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0150 : BasePool := (.leaf ⟨((3007, 976, -4940), (-5024,
    193,
    -3020), (-340, 5780, 935)), 1, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0151 : BasePool := (.node gPool2p28_pool28_part_0149
    gPool2p28_pool28_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0152 : BasePool := (.leaf ⟨((-2471, -5228, -980), (-4940,
    1855,
    2560), (-1972, 1904, -5185)), 1, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0153 : BasePool := (.leaf ⟨((2497, -5204, -1040), (-1396,
    -1753,
    5420), (-5120, -2060, -1985)), 1, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0154 : BasePool := (.node gPool2p28_pool28_part_0152
    gPool2p28_pool28_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0155 : BasePool := (.node gPool2p28_pool28_part_0151
    gPool2p28_pool28_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0156 : BasePool := (.node gPool2p28_pool28_part_0148
    gPool2p28_pool28_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0157 : BasePool := (.node gPool2p28_pool28_part_0141
    gPool2p28_pool28_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0158 : BasePool := (.leaf ⟨((-4063,
    2516, -3400), (2284, -2663, -4700), (-3560, -4580, 865)), 1, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0159 : BasePool := (.leaf ⟨((-5273,
    -2564, -140), (-964, 2273, -5320), (2380, -4760, -2465)), 1, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0160 : BasePool := (.node gPool2p28_pool28_part_0158
    gPool2p28_pool28_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0161 : BasePool := (.leaf ⟨((2999, -4720, -1768), (3568,
    535, 4624), (-3560, -3440, 3145)), 1, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0162 : BasePool := (.leaf ⟨((1895,
    5540, -340), (-164, 415, 5848), (5548, -1880, 289)), 1, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0163 : BasePool := (.node gPool2p28_pool28_part_0161
    gPool2p28_pool28_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0164 : BasePool := (.node gPool2p28_pool28_part_0160
    gPool2p28_pool28_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0165 : BasePool := (.leaf ⟨((-65, -5360, 2380), (4576,
    -1535, -3332), (3668, 1820, 4199)), 1, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0166 : BasePool := (.leaf ⟨((2377,
    -5000, 1936), (-5240, -2615, -320), (1136, -1600, -5527)), 1, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0167 : BasePool := (.node gPool2p28_pool28_part_0165
    gPool2p28_pool28_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0168 : BasePool := (.leaf ⟨((-935, -3740, 4420), (-5764,
    1025, -352), (-548, -4400, -3839)), 1, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0169 : BasePool := (.leaf ⟨((-1537, 5660, -16), (3580,
    985,
    4540), (4384, 1180, -3713)), 1, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0170 : BasePool := (.node gPool2p28_pool28_part_0168
    gPool2p28_pool28_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0171 : BasePool := (.node gPool2p28_pool28_part_0167
    gPool2p28_pool28_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0172 : BasePool := (.node gPool2p28_pool28_part_0164
    gPool2p28_pool28_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0173 : BasePool := (.leaf ⟨((1255, -5540, -1460), (5596,
    865, 1528), (-1228, -1720, 5471)), 1, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0174 : BasePool := (.leaf ⟨((-1825, 5240, -1900), (-5176,
    -2335, -1468), (-2068, 1220, 5351)), 1, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0175 : BasePool := (.node gPool2p28_pool28_part_0173
    gPool2p28_pool28_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0176 : BasePool := (.leaf ⟨((-3017, 2680, -4256), (-5000,
    -2135, 2200), (-544, 4760, 3383)), 1, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0177 : BasePool := (.leaf ⟨((5089, 2680, -1148), (2648,
    -5215, -436), (-1220, -140, -5735)), 1, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0178 : BasePool := (.node gPool2p28_pool28_part_0176
    gPool2p28_pool28_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0179 : BasePool := (.node gPool2p28_pool28_part_0175
    gPool2p28_pool28_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0180 : BasePool := (.leaf ⟨((1921, -2720, 4828), (-3728,
    -4415, -1004), (4100, -2740, -3175)), 1,
    2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0181 : BasePool := (.leaf ⟨((4903, 2140, 2404), (-380,
    4735,
    -3440), (-3196, 2720, 4097)), 1, 2, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0182 : BasePool := (.node gPool2p28_pool28_part_0180
    gPool2p28_pool28_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0183 : BasePool := (.leaf ⟨((-5665, -1480, -340), (88,
    991,
    -5780), (1516, -5588, -935)), 1, 4, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0184 : BasePool := (.leaf ⟨((-3415, -280, 4760), (-4648,
    -1111, -3400), (1064, -5752, 425)), 1, 4, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0185 : BasePool := (.node gPool2p28_pool28_part_0183
    gPool2p28_pool28_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0186 : BasePool := (.node gPool2p28_pool28_part_0182
    gPool2p28_pool28_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0187 : BasePool := (.node gPool2p28_pool28_part_0179
    gPool2p28_pool28_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0188 : BasePool := (.node gPool2p28_pool28_part_0172
    gPool2p28_pool28_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0189 : BasePool := (.node gPool2p28_pool28_part_0157
    gPool2p28_pool28_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0190 : BasePool := (.leaf ⟨((-2849, 5032, -980), (5000,
    2975, 740),
    (1132, -476, -5735)), 1, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0191 : BasePool := (.leaf ⟨((-1601, 5068, -2480), (-5420,
    -665, 2140), (1568,
    2876, 4865)), 1, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0192 : BasePool := (.node gPool2p28_pool28_part_0190
    gPool2p28_pool28_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0193 : BasePool := (.leaf ⟨((-1207, -4624, -3400), (1424,
    -3607, 4400),
    (-5560, 80, 1865)), 1, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0194 : BasePool := (.leaf ⟨((-1591, -712, 5600), (-5320,
    2135, -1240), (-1888,
    -5416, -1225)), 1, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0195 : BasePool := (.node gPool2p28_pool28_part_0193
    gPool2p28_pool28_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0196 : BasePool := (.node gPool2p28_pool28_part_0192
    gPool2p28_pool28_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0197 : BasePool := (.leaf ⟨((289, 5848, 340), (1880,
    -415,
    5540),
    (5548, -164, -1895)), 1, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0198 : BasePool := (.leaf ⟨((1895, -3460, 4340), (-4228,
    -3871, -1240),
    (3596, -2728, -3745)), 1, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0199 : BasePool := (.node gPool2p28_pool28_part_0197
    gPool2p28_pool28_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0200 : BasePool := (.leaf ⟨((73, -5864, -80), (536, -73,
    5840),
    (-5840, -80, 535)), 1, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0201 : BasePool := (.leaf ⟨((2215, 340, -5420), (3820,
    4063,
    1816), (3860,
    -4216, 1313)), 1, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0202 : BasePool := (.node gPool2p28_pool28_part_0200
    gPool2p28_pool28_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0203 : BasePool := (.node gPool2p28_pool28_part_0199
    gPool2p28_pool28_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0204 : BasePool := (.node gPool2p28_pool28_part_0196
    gPool2p28_pool28_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0205 : BasePool := (.leaf ⟨((-1055, 2104, -5372), (-4840,
    -3295, -340), (-3140, 4372, 2329)), 1, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0206 : BasePool := (.leaf ⟨((-935, -5780, 340), (3020,
    -193,
    5024), (-4940, 976, 3007)), 1, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0207 : BasePool := (.node gPool2p28_pool28_part_0205
    gPool2p28_pool28_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0208 : BasePool := (.leaf ⟨((2215, -4748, -2636), (-5420,
    -2111, -752), (-340, 2720, -5185)), 1, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0209 : BasePool := (.leaf ⟨((-5065, -1480, -2560), (1480,
    3127, -4736), (2560, -4736, -2327)), 1, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0210 : BasePool := (.node gPool2p28_pool28_part_0208
    gPool2p28_pool28_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0211 : BasePool := (.node gPool2p28_pool28_part_0207
    gPool2p28_pool28_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0212 : BasePool := (.leaf ⟨((1975, -5096,
    2128), (4760, 425, -3400), (2800, 2872, 4279)), 1, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0213 : BasePool := (.leaf ⟨((1225, -3200, 4760),
    (2368, -4151, -3400), (5224, 2632, 425)), 2, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0214 : BasePool := (.node gPool2p28_pool28_part_0212
    gPool2p28_pool28_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0215 : BasePool := (.leaf ⟨((-479, -872, 5780),
    (-3880, 4385, 340), (-4372, -3796, -935)), 2, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0216 : BasePool := (.leaf ⟨((457, 5176, 2720), (5576,
    -1207, 1360), (1760, 2480, -5015)), 2, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0217 : BasePool := (.node gPool2p28_pool28_part_0215
    gPool2p28_pool28_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0218 : BasePool := (.node gPool2p28_pool28_part_0214
    gPool2p28_pool28_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0219 : BasePool := (.node gPool2p28_pool28_part_0211
    gPool2p28_pool28_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0220 : BasePool := (.node gPool2p28_pool28_part_0204
    gPool2p28_pool28_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0221 : BasePool := (.leaf ⟨((-2327, -4736, -2560), (4736,
    -3127, 1480), (-2560, -1480, 5065)), 2, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0222 : BasePool := (.leaf ⟨((1591, 1888, -5320), (-5600,
    1225, -1240), (712, 5416, 2135)), 2, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0223 : BasePool := (.node gPool2p28_pool28_part_0221
    gPool2p28_pool28_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0224 : BasePool := (.leaf ⟨((4223, 4064, 220), (-1936,
    1727,
    5260), (3580, -3860, 2585)), 2, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0225 : BasePool := (.leaf ⟨((1375,
    -5000, -2740), (-5528, -479, -1900), (1396, 3028, -4825)), 2, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0226 : BasePool := (.node gPool2p28_pool28_part_0224
    gPool2p28_pool28_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0227 : BasePool := (.node gPool2p28_pool28_part_0223
    gPool2p28_pool28_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0228 : BasePool := (.leaf ⟨((3041, 2888, -4100), (5000,
    -1375, 2740), (388, -4916, -3175)), 2, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0229 : BasePool := (.leaf ⟨((2497, -5204, 1040), (-1396,
    -1753, -5420), (5120, 2060, -1985)), 2, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0230 : BasePool := (.node gPool2p28_pool28_part_0228
    gPool2p28_pool28_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0231 : BasePool := (.leaf ⟨((-1207, 3824, -4280), (4624,
    -1943, -3040), (-3400, -4000, -2615)), 2, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0232 : BasePool := (.leaf ⟨((-665, -740, 5780), (4964,
    2975,
    952), (-3052, 5000, 289)), 2, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0233 : BasePool := (.node gPool2p28_pool28_part_0231
    gPool2p28_pool28_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0234 : BasePool := (.node gPool2p28_pool28_part_0230
    gPool2p28_pool28_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0235 : BasePool := (.node gPool2p28_pool28_part_0227
    gPool2p28_pool28_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0236 : BasePool := (.leaf ⟨((-4417, -3820, 544), (140,
    -985,
    -5780), (3856, -4340, 833)), 2, 2, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0237 : BasePool := (.leaf ⟨((-4169, -2840, -2992), (3992,
    -1705, -3944), (1040, -4840, 3145)), 2, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0238 : BasePool := (.node gPool2p28_pool28_part_0236
    gPool2p28_pool28_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0239 : BasePool := (.leaf ⟨((-2777, 4900, -1636), (-3460,
    -385, 4720), (3836, 3200, 3073)), 2, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0240 : BasePool := (.leaf ⟨((2273, -5320, 964), (-4760,
    -2465, -2380), (2564, 140, -5273)), 2, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0241 : BasePool := (.node gPool2p28_pool28_part_0239
    gPool2p28_pool28_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0242 : BasePool := (.node gPool2p28_pool28_part_0238
    gPool2p28_pool28_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0243 : BasePool := (.leaf ⟨((-2615, 4960, -1720), (-2144,
    745, 5408), (4792, 3040, 1481)), 2, 2,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0244 : BasePool := (.leaf ⟨((535, 1360, -5680), (-2896,
    5015, 928), (5072, 2720, 1129)), 2, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0245 : BasePool := (.node gPool2p28_pool28_part_0243
    gPool2p28_pool28_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0246 : BasePool := (.leaf ⟨((4967, 1460, -2756), (2860,
    -65,
    5120), (1244, -5680, -767)), 2, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0247 : BasePool := (.leaf ⟨((3169, 1180, -4792), (4708,
    985,
    3356), (1480, -5660, -415)), 2, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0248 : BasePool := (.node gPool2p28_pool28_part_0246
    gPool2p28_pool28_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0249 : BasePool := (.node gPool2p28_pool28_part_0245
    gPool2p28_pool28_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0250 : BasePool := (.node gPool2p28_pool28_part_0242
    gPool2p28_pool28_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0251 : BasePool := (.node gPool2p28_pool28_part_0235
    gPool2p28_pool28_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0252 : BasePool := (.node gPool2p28_pool28_part_0220
    gPool2p28_pool28_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0253 : BasePool := (.node gPool2p28_pool28_part_0189
    gPool2p28_pool28_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0254 : BasePool := (.node gPool2p28_pool28_part_0126
    gPool2p28_pool28_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0255 : BasePool := (.leaf ⟨((833, -5644, 1360), (5356,
    217,
    -2380), (2240, 1580, 5185)), 2, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0256 : BasePool := (.leaf ⟨((703, -5504, -1900), (-4496,
    703, -3700),
    (3700, 1900, -4135)), 2, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0257 : BasePool := (.node gPool2p28_pool28_part_0255
    gPool2p28_pool28_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0258 : BasePool := (.leaf ⟨((4505, -340, -3740), (3532,
    -1601, 4400),
    (-1276, -5632, -1025)), 2, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0259 : BasePool := (.leaf ⟨((1225, -5600, -1240), (1888,
    1591, -5320),
    (5416, 712, 2135)), 2, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0260 : BasePool := (.node gPool2p28_pool28_part_0258
    gPool2p28_pool28_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0261 : BasePool := (.node gPool2p28_pool28_part_0257
    gPool2p28_pool28_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0262 : BasePool := (.leaf ⟨((2327, 1664, -5120), (-1664,
    5527,
    1040), (5120, 1040, 2665)), 2, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0263 : BasePool := (.leaf ⟨((95, 4940, 3160), (52, -3161,
    4940), (5864,
    -52, -95)), 2, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0264 : BasePool := (.node gPool2p28_pool28_part_0262
    gPool2p28_pool28_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0265 : BasePool := (.leaf ⟨((-311, 5248, 2600), (-320,
    -2615, 5240), (5848,
    136, 425)), 2, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0266 : BasePool := (.leaf ⟨((-3937, -3784, 2140), (-2216,
    -737, -5380), (3740, -4420,
    -935)), 2, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0267 : BasePool := (.node gPool2p28_pool28_part_0265
    gPool2p28_pool28_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0268 : BasePool := (.node gPool2p28_pool28_part_0264
    gPool2p28_pool28_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0269 : BasePool := (.node gPool2p28_pool28_part_0261
    gPool2p28_pool28_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0270 : BasePool := (.leaf ⟨((5065, 1480, -2560), (-2872,
    3671,
    -3560), (704, 4328, 3895)), 2, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0271 : BasePool := (.leaf ⟨((-2975, 5032, 476), (-5000,
    -2849, -1132),
    (-740, -980, 5735)), 2, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0272 : BasePool := (.node gPool2p28_pool28_part_0270
    gPool2p28_pool28_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0273 : BasePool := (.leaf ⟨((-2335, -3460, 4120), (-3260,
    -2663,
    -4084), (4280, -3916, -863)), 2, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0274 : BasePool := (.leaf ⟨((-4375, -1216, 3712), (2240,
    3785, 3880),
    (-3200, 4312, -2359)), 2, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0275 : BasePool := (.node gPool2p28_pool28_part_0273
    gPool2p28_pool28_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0276 : BasePool := (.node gPool2p28_pool28_part_0272
    gPool2p28_pool28_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0277 : BasePool := (.leaf ⟨((1055, 5756, -392), (-1540,
    665, 5620), (5560, -908, 1631)), 2, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0278 : BasePool := (.leaf ⟨((1825, 2068, -5176), (-1900,
    5351,
    1468), (5240, 1220, 2335)), 2, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0279 : BasePool := (.node gPool2p28_pool28_part_0277
    gPool2p28_pool28_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0280 : BasePool := (.leaf ⟨((-2465, -4340, 3080), (-2380,
    -2137, -4916), (4760, -3316, -863)), 2, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0281 : BasePool := (.leaf ⟨((1225, 2368, -5224), (3200,
    4151,
    2632), (4760, -3400, -425)), 2, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0282 : BasePool := (.node gPool2p28_pool28_part_0280
    gPool2p28_pool28_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0283 : BasePool := (.node gPool2p28_pool28_part_0279
    gPool2p28_pool28_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0284 : BasePool := (.node gPool2p28_pool28_part_0276
    gPool2p28_pool28_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0285 : BasePool := (.node gPool2p28_pool28_part_0269
    gPool2p28_pool28_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0286 : BasePool := (.leaf ⟨((425,
    -136, 5848), (-760, -5815, -80), (5800, -752, -439)), 2, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0287 : BasePool := (.leaf ⟨((2215, -2636,
    4748), (-340, -5185, -2720), (5420, 752, -2111)), 2, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0288 : BasePool := (.node gPool2p28_pool28_part_0286
    gPool2p28_pool28_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0289 : BasePool := (.leaf ⟨((4135, 4084,
    788), (-2860, 1985, 4720), (3020, -3712, 3391)), 2, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0290 : BasePool := (.leaf ⟨((3175, 268, -4924),
    (-3700, 4001, -2168), (3260, 4280, 2335)), 2, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0291 : BasePool := (.node gPool2p28_pool28_part_0289
    gPool2p28_pool28_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0292 : BasePool := (.node gPool2p28_pool28_part_0288
    gPool2p28_pool28_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0293 : BasePool := (.leaf ⟨((4135,
    3700, -1900), (-3020, 4513, 2216), (2860, -584, 5087)), 2, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0294 : BasePool := (.leaf ⟨((577, -5164,
    -2720), (-5836, -473, -340), (80, 2740, -5185)), 3, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0295 : BasePool := (.node gPool2p28_pool28_part_0293
    gPool2p28_pool28_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0296 : BasePool := (.leaf ⟨((2273, 964,
    -5320), (2564, -5273, 140), (-4760, -2380, -2465)), 3, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0297 : BasePool := (.leaf ⟨((3073, -1636,
    4720), (-3836, 2777, 3460), (-3200, -4900, 385)), 3, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0298 : BasePool := (.node gPool2p28_pool28_part_0296
    gPool2p28_pool28_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0299 : BasePool := (.node gPool2p28_pool28_part_0295
    gPool2p28_pool28_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0300 : BasePool := (.node gPool2p28_pool28_part_0292
    gPool2p28_pool28_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0301 : BasePool := (.leaf ⟨((2791, -1612, 4900), (4340,
    3745, -1240), (-2788, 4216, 2975)), 3, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0302 : BasePool := (.leaf ⟨((2465, -3080, 4340), (-952,
    -4961, -2980), (5236, 548, -2585)), 3, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0303 : BasePool := (.node gPool2p28_pool28_part_0301
    gPool2p28_pool28_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0304 : BasePool := (.leaf ⟨((991, 5780, 88), (-5588, 935,
    1516), (1480, -340, 5665)), 3, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0305 : BasePool := (.leaf ⟨((-793, 4900, -3124), (-5500,
    385, 2000), (1876, 3200, 4543)), 3, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0306 : BasePool := (.node gPool2p28_pool28_part_0304
    gPool2p28_pool28_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0307 : BasePool := (.node gPool2p28_pool28_part_0303
    gPool2p28_pool28_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0308 : BasePool := (.leaf ⟨((4351, 80, -3932), (-2368,
    4735,
    -2524), (3140, 3460, 3545)), 3, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0309 : BasePool := (.leaf ⟨((-2905, 4660, 2060), (916,
    -1855, 5488), (5012, 3040, 191)), 3, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0310 : BasePool := (.node gPool2p28_pool28_part_0308
    gPool2p28_pool28_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0311 : BasePool := (.leaf ⟨((511, 1820, -5552), (-5252,
    2585, 364), (2560, 4940, 1855)), 3, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0312 : BasePool := (.leaf ⟨((2905,
    3740, 3460), (-4964, 2975, 952), (-1148, -3400, 4639)), 3, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0313 : BasePool := (.node gPool2p28_pool28_part_0311
    gPool2p28_pool28_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0314 : BasePool := (.node gPool2p28_pool28_part_0310
    gPool2p28_pool28_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0315 : BasePool := (.node gPool2p28_pool28_part_0307
    gPool2p28_pool28_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0316 : BasePool := (.node gPool2p28_pool28_part_0300
    gPool2p28_pool28_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0317 : BasePool := (.node gPool2p28_pool28_part_0285
    gPool2p28_pool28_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0318 : BasePool := (.leaf ⟨((-425, 4760, 3400), (5224,
    -1225, 2368), (2632, 3200, -4151)), 3, 3, 9,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0319 : BasePool := (.leaf ⟨((1865, 5560, 80), (-5176,
    1705,
    2168), (2032, -760, 5449)), 3, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0320 : BasePool := (.node gPool2p28_pool28_part_0318
    gPool2p28_pool28_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0321 : BasePool := (.leaf ⟨((767, 5680, 1244), (-5120,
    65,
    2860), (2756, -1460, 4967)), 3, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0322 : BasePool := (.leaf ⟨((-4543, -3200, -1876),
    (-2000,
    -385, 5500), (-3124, 4900, -793)), 3, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0323 : BasePool := (.node gPool2p28_pool28_part_0321
    gPool2p28_pool28_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0324 : BasePool := (.node gPool2p28_pool28_part_0320
    gPool2p28_pool28_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0325 : BasePool := (.leaf ⟨((-4903, -2900, -1396), (1580,
    -4385, 3560), (-2804, 2600, 4447)), 3, 3, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0326 : BasePool := (.leaf ⟨((-5473, -1820, 1064), (1820,
    -2585, 4940), (-1064, 4940, 2977)), 3, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0327 : BasePool := (.node gPool2p28_pool28_part_0325
    gPool2p28_pool28_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0328 : BasePool := (.leaf ⟨((2975, 1240, -4900), (4216,
    -3745, 1612), (-2788, -4340, -2791)), 3, 3, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0329 : BasePool := (.leaf ⟨((-1847, -3304, 4480), (-5096,
    2903, 40), (-2240, -3880, -3785)), 3, 4, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0330 : BasePool := (.node gPool2p28_pool28_part_0328
    gPool2p28_pool28_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0331 : BasePool := (.node gPool2p28_pool28_part_0327
    gPool2p28_pool28_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0332 : BasePool := (.node gPool2p28_pool28_part_0324
    gPool2p28_pool28_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0333 : BasePool := (.leaf ⟨((-641, -4912, -3140), (5120,
    -1985, 2060), (-2788,
    -2516, 4505)), 3, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0334 : BasePool := (.leaf ⟨((1055, 5572, 1496), (3260,
    679,
    -4828), (-4760, 1700,
    -2975)), 3, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0335 : BasePool := (.node gPool2p28_pool28_part_0333
    gPool2p28_pool28_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0336 : BasePool := (.leaf ⟨((-4415, -2740, -2720), (3860,
    -3047, -3196), (80,
    -4196, 4097)), 3, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0337 : BasePool := (.leaf ⟨((-1535, 1508, -5456), (-5380,
    1369, 1892), (1760, 5500,
    1025)), 3, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0338 : BasePool := (.node gPool2p28_pool28_part_0336
    gPool2p28_pool28_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0339 : BasePool := (.node gPool2p28_pool28_part_0335
    gPool2p28_pool28_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0340 : BasePool := (.leaf ⟨((-4505, -1276, 3532), (-3740,
    1025, -4400),
    (340, -5632, -1601)), 3, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0341 : BasePool := (.leaf ⟨((665, -4604, 3572), (4060,
    2945,
    3040), (-4180,
    2128, 3521)), 3, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0342 : BasePool := (.node gPool2p28_pool28_part_0340
    gPool2p28_pool28_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0343 : BasePool := (.leaf ⟨((3295, 3176, -3668), (-4760,
    2975, -1700), (940,
    3932, 4249)), 3, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0344 : BasePool := (.leaf ⟨((-2585, -220, 5260), (3580,
    4223, 1936), (-3860, 4064,
    -1727)), 3, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0345 : BasePool := (.node gPool2p28_pool28_part_0343
    gPool2p28_pool28_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0346 : BasePool := (.node gPool2p28_pool28_part_0342
    gPool2p28_pool28_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0347 : BasePool := (.node gPool2p28_pool28_part_0339
    gPool2p28_pool28_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0348 : BasePool := (.node gPool2p28_pool28_part_0332
    gPool2p28_pool28_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0349 : BasePool := (.leaf ⟨((-5695, -1088, 884), (1040,
    -5759, -388), (940, -220, 5785)), 3, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0350 : BasePool := (.leaf ⟨((-3565, 1610, 4370), (-3910,
    1955,
    -3910), (-2530, -5290, -115)), 1, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0351 : BasePool := (.node gPool2p28_pool28_part_0349
    gPool2p28_pool28_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0352 : BasePool := (.leaf ⟨((4777, 3400, 136), (-136,
    425,
    -5848), (-3400, 4760, 425)), 1, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0353 : BasePool := (.leaf ⟨((4505, -340, 3740), (-1972,
    -5185, 1904),
    (3196, -2720, -4097)), 1, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0354 : BasePool := (.node gPool2p28_pool28_part_0352
    gPool2p28_pool28_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0355 : BasePool := (.node gPool2p28_pool28_part_0351
    gPool2p28_pool28_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0356 : BasePool := (.leaf ⟨((2839, -2720, 4352), (2720,
    5015, 1360), (-4352, 1360, 3689)), 2, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0357 : BasePool := (.leaf ⟨((4505, 2516, -2788), (-340,
    -4063,
    -4216), (-3740, 3400, -2975)), 1, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0358 : BasePool := (.node gPool2p28_pool28_part_0356
    gPool2p28_pool28_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0359 : BasePool := (.leaf ⟨((425, 1768, 5576), (-4760,
    -3145,
    1360), (3400, -4624, 1207)), 3, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0360 : BasePool := (.leaf ⟨((665, 740, -5780), (5420,
    -2215,
    340),
    (-2140, -5380, -935)), 2, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0361 : BasePool := (.node gPool2p28_pool28_part_0359
    gPool2p28_pool28_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0362 : BasePool := (.node gPool2p28_pool28_part_0358
    gPool2p28_pool28_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0363 : BasePool := (.node gPool2p28_pool28_part_0355
    gPool2p28_pool28_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0364 : BasePool := (.leaf ⟨((-5215, -2420, 1160),
    (-2060, 1985, -5120), (1720, -4960, -2615)), 3, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0365 : BasePool := (.leaf ⟨((-935, 5644, -1292),
    (5780, 833, -544), (-340, -1360, -5695)), 1, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0366 : BasePool := (.node gPool2p28_pool28_part_0364
    gPool2p28_pool28_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0367 : BasePool := (.leaf ⟨((1255, -3740, -4340),
    (1460, 4505, -3460), (5540, -340, 1895)), 1, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0368 : BasePool := (.leaf ⟨((865, -4700, 3400), (-100,
    3425, 4760), (-5800, -760, 425)), 1, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0369 : BasePool := (.node gPool2p28_pool28_part_0367
    gPool2p28_pool28_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0370 : BasePool := (.node gPool2p28_pool28_part_0366
    gPool2p28_pool28_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0371 : BasePool := (.leaf ⟨((2135, 4760, -2680),
    (-5320, 2465, 140), (1240, 2380, 5215)), 1, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0372 : BasePool := (.leaf ⟨((-935, -3740, 4420), (2420,
    3815, 3740), (-5260, 2420, 935)), 1, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0373 : BasePool := (.node gPool2p28_pool28_part_0371
    gPool2p28_pool28_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0374 : BasePool := (.leaf ⟨((-985, -1180, 5660), (-140,
    -5735, -1220), (5780, -340, 935)), 1, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0375 : BasePool := (.leaf ⟨((535, 2320, -5360), (1360,
    5185,
    2380), (5680, -1460, -65)), 1, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0376 : BasePool := (.node gPool2p28_pool28_part_0374
    gPool2p28_pool28_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0377 : BasePool := (.node gPool2p28_pool28_part_0373
    gPool2p28_pool28_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0378 : BasePool := (.node gPool2p28_pool28_part_0370
    gPool2p28_pool28_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0379 : BasePool := (.node gPool2p28_pool28_part_0363
    gPool2p28_pool28_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0380 : BasePool := (.node gPool2p28_pool28_part_0348
    gPool2p28_pool28_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0381 : BasePool := (.node gPool2p28_pool28_part_0317
    gPool2p28_pool28_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0382 : BasePool := (.leaf ⟨((-3069, -1530, 4758), (-3510,
    -3315, -3330), (3558, -4590, 819)), 0, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0383 : BasePool := (.leaf ⟨((1255, -1460, -5540), (-3740,
    -4505, 340), (-4340, 3460, -1895)), 1, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0384 : BasePool := (.node gPool2p28_pool28_part_0382
    gPool2p28_pool28_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0385 : BasePool := (.leaf ⟨((2905, -2060, 4660), (-3740,
    -4505, 340), (3460, -3140, -3545)), 1, 0, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0386 : BasePool := (.leaf ⟨((675, 4650, -3510), (4854,
    -2403, -2250), (-3222, -2646, -4125)), 0, 1, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0387 : BasePool := (.node gPool2p28_pool28_part_0385
    gPool2p28_pool28_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0388 : BasePool := (.node gPool2p28_pool28_part_0384
    gPool2p28_pool28_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0389 : BasePool := (.leaf ⟨((4275, 1950, -3510), (3666,
    -3987, 2250), (-1638, -3834,
    -4125)), 0, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0390 : BasePool := (.leaf ⟨((819, 4590, -3558), (3330,
    -3315, -3510), (-4758, -1530,
    -3069)), 0, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0391 : BasePool := (.node gPool2p28_pool28_part_0389
    gPool2p28_pool28_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0392 : BasePool := (.leaf ⟨((627, -450, -5814), (-4014,
    -4275, -102), (-4230,
    3990, -765)), 0, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0393 : BasePool := (.leaf ⟨((723, 270, -5814), (1314,
    -5715,
    -102), (-5670, -1290,
    -765)), 0, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0394 : BasePool := (.node gPool2p28_pool28_part_0392
    gPool2p28_pool28_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0395 : BasePool := (.node gPool2p28_pool28_part_0391
    gPool2p28_pool28_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0396 : BasePool := (.node gPool2p28_pool28_part_0388
    gPool2p28_pool28_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0397 : BasePool := (.leaf ⟨((4995, -990, -2910), (1458,
    -4125,
    3906), (-2706, -4050, -3267)), 0, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0398 : BasePool := (.leaf ⟨((-2403, -2646, 4650), (2250,
    4125,
    3510), (-4854, 3222, -675)), 0, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0399 : BasePool := (.node gPool2p28_pool28_part_0397
    gPool2p28_pool28_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0400 : BasePool := (.leaf ⟨((4327, -3164, 2380), (3836,
    4223,
    -1360), (-980, 2560, 5185)), 1, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0401 : BasePool := (.leaf ⟨((-3425, 100, -4760), (-2212,
    5159, 1700),
    (4216, 2788, -2975)), 1, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0402 : BasePool := (.node gPool2p28_pool28_part_0400
    gPool2p28_pool28_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0403 : BasePool := (.node gPool2p28_pool28_part_0399
    gPool2p28_pool28_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0404 : BasePool := (.leaf ⟨((-1921, 5372, -1360), (5540,
    1895, -340), (128, -1396, -5695)), 1, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0405 : BasePool := (.leaf ⟨((-2719, 3740, 3608), (-1892,
    -4505,
    3244), (4840, 340, 3295)), 1, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0406 : BasePool := (.node gPool2p28_pool28_part_0404
    gPool2p28_pool28_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0407 : BasePool := (.leaf ⟨((-1631, 5560, -908), (-392,
    -1055,
    -5756), (-5620, -1540, 665)), 1, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0408 : BasePool := (.leaf ⟨((257, 1724, 5600), (476,
    -5593,
    1700),
    (5840, 380, -385)), 1, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0409 : BasePool := (.node gPool2p28_pool28_part_0407
    gPool2p28_pool28_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0410 : BasePool := (.node gPool2p28_pool28_part_0406
    gPool2p28_pool28_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0411 : BasePool := (.node gPool2p28_pool28_part_0403
    gPool2p28_pool28_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0412 : BasePool := (.node gPool2p28_pool28_part_0396
    gPool2p28_pool28_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0413 : BasePool := (.leaf ⟨((95, -3160, 4940),
    (1592, 4769, 3020), (-5644, 1292, 935)), 1, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0414 : BasePool := (.leaf ⟨((-2945, 1060, 4960), (-4868,
    -2201, -2420), (1424, -5332, 1985)), 1, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0415 : BasePool := (.node gPool2p28_pool28_part_0413
    gPool2p28_pool28_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0416 : BasePool := (.leaf ⟨((-1535, -80, 5660),
    (4672, -3329, 1220), (3196, 4828, 935)), 2, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0417 : BasePool := (.leaf ⟨((1895, -340, -5540), (-1396,
    -5695, -128), (-5372, 1360, -1921)), 2, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0418 : BasePool := (.node gPool2p28_pool28_part_0416
    gPool2p28_pool28_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0419 : BasePool := (.node gPool2p28_pool28_part_0415
    gPool2p28_pool28_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0420 : BasePool := (.leaf ⟨((-2239, 4340,
    -3248), (3052, -1895, -4636), (-4480, -3460, -1535)), 2, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0421 : BasePool := (.leaf ⟨((-193, -4720,
    -3476), (-4960, 1985, -2420), (3124, 2860, -4057)), 2, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0422 : BasePool := (.node gPool2p28_pool28_part_0420
    gPool2p28_pool28_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0423 : BasePool := (.leaf ⟨((4895,
    3140, 760), (-1348, 3239, -4700), (-2936, 3748, 3425)), 2, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0424 : BasePool := (.leaf ⟨((2111, -2720,
    4748), (752, 5185, 2636), (-5420, -340, 2215)), 3, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0425 : BasePool := (.node gPool2p28_pool28_part_0423
    gPool2p28_pool28_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0426 : BasePool := (.node gPool2p28_pool28_part_0422
    gPool2p28_pool28_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0427 : BasePool := (.node gPool2p28_pool28_part_0419
    gPool2p28_pool28_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0428 : BasePool := (.leaf ⟨((2497, -5260, -704), (340,
    935,
    -5780), (5296, 2420, 703)), 3, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0429 : BasePool := (.leaf ⟨((3097,
    -1900, -4604), (3820, 4385, 760), (3196, -3400, 3553)), 3, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0430 : BasePool := (.node gPool2p28_pool28_part_0428
    gPool2p28_pool28_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0431 : BasePool := (.leaf ⟨((-4511, -40, 3748), (-248,
    5855,
    -236), (-3740, -340, -4505)), 3, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0432 : BasePool := (.leaf ⟨((-1705, -632, 5576), (-5560,
    -599, -1768), (760, -5800, -425)), 3, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0433 : BasePool := (.node gPool2p28_pool28_part_0431
    gPool2p28_pool28_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0434 : BasePool := (.node gPool2p28_pool28_part_0430
    gPool2p28_pool28_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0435 : BasePool := (.leaf ⟨((-765, -1530, -5610), (-4590,
    -3315, 1530), (-3570, 4590, -765)), 0, 0, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0436 : BasePool := (.leaf ⟨((-115, 4370, -3910), (-2714,
    3427, 3910), (5198, 1886, 1955)), 1, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0437 : BasePool := (.node gPool2p28_pool28_part_0435
    gPool2p28_pool28_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0438 : BasePool := (.leaf ⟨((-5015, 2992, 544), (-1360,
    -3145, 4760), (2720, 3944, 3383)), 1, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0439 : BasePool := (.leaf ⟨((-2205, 2910, 4590), (-3690,
    2835, -3570), (-3990, -4230, 765)), 0, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0440 : BasePool := (.node gPool2p28_pool28_part_0438
    gPool2p28_pool28_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0441 : BasePool := (.node gPool2p28_pool28_part_0437
    gPool2p28_pool28_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0442 : BasePool := (.node gPool2p28_pool28_part_0434
    gPool2p28_pool28_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0443 : BasePool := (.node gPool2p28_pool28_part_0427
    gPool2p28_pool28_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0444 : BasePool := (.node gPool2p28_pool28_part_0412
    gPool2p28_pool28_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0445 : BasePool := (.leaf ⟨((45, 1710, -5610), (-2490,
    5085,
    1530), (5310,
    2370, 765)), 0, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0446 : BasePool := (.leaf ⟨((-2355, 2790, -4590), (-5310,
    -1965, 1530), (-810, 4770,
    3315)), 0, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0447 : BasePool := (.node gPool2p28_pool28_part_0445
    gPool2p28_pool28_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0448 : BasePool := (.leaf ⟨((-3427, -4370, 1886), (-2714,
    -115, -5198), (3910,
    -3910, -1955)), 3, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0449 : BasePool := (.leaf ⟨((-2585, -4420, 2860), (-4940,
    935, -3020), (1820, -3740,
    -4135)), 3, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0450 : BasePool := (.node gPool2p28_pool28_part_0448
    gPool2p28_pool28_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0451 : BasePool := (.node gPool2p28_pool28_part_0447
    gPool2p28_pool28_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0452 : BasePool := (.leaf ⟨((-765, 1530, 5610), (4230,
    4029,
    -522),
    (-3990, 3978, -1629)), 0, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0453 : BasePool := (.leaf ⟨((-1005, -1566, -5562), (4590,
    3213, -1734),
    (3510, -4650, 675)), 0, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0454 : BasePool := (.node gPool2p28_pool28_part_0452
    gPool2p28_pool28_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0455 : BasePool := (.leaf ⟨((5815, -560, 520), (656,
    5705,
    -1192),
    (-392, 1240, 5719)), 1, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0456 : BasePool := (.leaf ⟨((1367, -4456, 3560), (3944,
    3383, 2720), (-4120,
    1760, 3785)), 1, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0457 : BasePool := (.node gPool2p28_pool28_part_0455
    gPool2p28_pool28_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0458 : BasePool := (.node gPool2p28_pool28_part_0454
    gPool2p28_pool28_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0459 : BasePool := (.node gPool2p28_pool28_part_0451
    gPool2p28_pool28_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0460 : BasePool := (.leaf ⟨((-1313, -1816, -5420),
    (-4216,
    4063, -340), (3860, 3820, -2215)), 3, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0461 : BasePool := (.leaf ⟨((-4275, -3510, -1950), (1950,
    675,
    -5490), (3510, -4650, 675)), 0, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0462 : BasePool := (.node gPool2p28_pool28_part_0460
    gPool2p28_pool28_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0463 : BasePool := (.leaf ⟨((-5287, -2380, -884), (-2516,
    5185, 1088), (340, 1360, -5695)), 2, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0464 : BasePool := (.leaf ⟨((5015, 2720, -1360), (-3040,
    4415,
    -2380), (-80, 2740, 5185)), 1, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0465 : BasePool := (.node gPool2p28_pool28_part_0463
    gPool2p28_pool28_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0466 : BasePool := (.node gPool2p28_pool28_part_0462
    gPool2p28_pool28_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0467 : BasePool := (.leaf ⟨((-333, 5406, 2250), (5730,
    765, -990), (-1206, 2142, -5325)), 0, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0468 : BasePool := (.leaf ⟨((-5043, -1530, -2574), (2826,
    -765,
    -5082), (990, -5610, 1395)), 0, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0469 : BasePool := (.node gPool2p28_pool28_part_0467
    gPool2p28_pool28_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0470 : BasePool := (.leaf ⟨((-1059, 1530, -5562), (5670,
    -765,
    -1290), (-1062, -5610, -1341)), 0, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0471 : BasePool := (.leaf ⟨((-3213, -630, 4866), (-3366,
    4515,
    -1638), (-3570, -3690, -2835)), 0, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0472 : BasePool := (.node gPool2p28_pool28_part_0470
    gPool2p28_pool28_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0473 : BasePool := (.node gPool2p28_pool28_part_0469
    gPool2p28_pool28_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0474 : BasePool := (.node gPool2p28_pool28_part_0466
    gPool2p28_pool28_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0475 : BasePool := (.node gPool2p28_pool28_part_0459
    gPool2p28_pool28_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0476 : BasePool := (.leaf ⟨((1155,
    -3690, 4410), (-5418, -2205, -426), (1926, -3990, -3843)), 0, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0477 : BasePool := (.leaf ⟨((-5661,
    -630, 1398), (1530, -1965, 5310), (-102, 5490, 2061)), 0, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0478 : BasePool := (.node gPool2p28_pool28_part_0476
    gPool2p28_pool28_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0479 : BasePool := (.leaf ⟨((-4631,
    -2000, 2992), (2608, -5225, 544), (2480, 1760, 5015)), 1, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0480 : BasePool := (.leaf ⟨((-5833, -280,
    -544), (280, 3415, -4760), (544, -4760, -3383)), 1, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0481 : BasePool := (.node gPool2p28_pool28_part_0479
    gPool2p28_pool28_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0482 : BasePool := (.node gPool2p28_pool28_part_0478
    gPool2p28_pool28_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0483 : BasePool := (.leaf ⟨((1375,
    2740, -5000), (1396, 4825, 3028), (5528, -1900, 479)), 1, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0484 : BasePool := (.leaf ⟨((665, 740,
    5780), (-1540, 5633, -544), (-5620, -1456, 833)), 1, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0485 : BasePool := (.node gPool2p28_pool28_part_0483
    gPool2p28_pool28_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0486 : BasePool := (.leaf ⟨((4895, 3140,
    760), (-3196, 4505, 1972), (472, -2060, 5471)), 2, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0487 : BasePool := (.leaf ⟨((-4735, -2720, -2140),
    (-3440, 4097, 2404), (380, 3196, -4903)), 3, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0488 : BasePool := (.node gPool2p28_pool28_part_0486
    gPool2p28_pool28_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0489 : BasePool := (.node gPool2p28_pool28_part_0485
    gPool2p28_pool28_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0490 : BasePool := (.node gPool2p28_pool28_part_0482
    gPool2p28_pool28_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0491 : BasePool := (.leaf ⟨((-2975, 476, 5032), (-3740,
    -4135, -1820), (3400, -4132, 2401)), 3, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0492 : BasePool := (.leaf ⟨((1955, -1610, -5290), (782,
    5635, -1426), (5474, -230, 2093)), 3, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0493 : BasePool := (.node gPool2p28_pool28_part_0491
    gPool2p28_pool28_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0494 : BasePool := (.leaf ⟨((115, -506, -5842), (2530,
    -5267, 506), (-5290, -2530, 115)), 2, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0495 : BasePool := (.leaf ⟨((1255,
    -3740, 4340), (1460, 4505, 3460), (-5540, 340, 1895)), 2, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0496 : BasePool := (.node gPool2p28_pool28_part_0494
    gPool2p28_pool28_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0497 : BasePool := (.node gPool2p28_pool28_part_0493
    gPool2p28_pool28_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0498 : BasePool := (.leaf ⟨((-1869, 2142, 5130), (4158,
    4131, -210), (-3690, 3570, -2835)), 0, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0499 : BasePool := (.leaf ⟨((3651,
    1782, 4230), (4518, -2349, -2910), (810, 5070, -2835)), 0, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0500 : BasePool := (.node gPool2p28_pool28_part_0498
    gPool2p28_pool28_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0501 : BasePool := (.leaf ⟨((5185,
    -2380, 1360), (2516, 5287, -340), (-1088, 884, 5695)), 3, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0502 : BasePool := (.leaf ⟨((535, -3440,
    4720), (-80, 4735, 3460), (-5840, -380, 385)), 1, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0503 : BasePool := (.node gPool2p28_pool28_part_0501
    gPool2p28_pool28_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0504 : BasePool := (.node gPool2p28_pool28_part_0500
    gPool2p28_pool28_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0505 : BasePool := (.node gPool2p28_pool28_part_0497
    gPool2p28_pool28_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0506 : BasePool := (.node gPool2p28_pool28_part_0490
    gPool2p28_pool28_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0507 : BasePool := (.node gPool2p28_pool28_part_0475
    gPool2p28_pool28_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0508 : BasePool := (.node gPool2p28_pool28_part_0444
    gPool2p28_pool28_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0509 : BasePool := (.node gPool2p28_pool28_part_0381
    gPool2p28_pool28_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p28_pool28_part_0510 : BasePool := (.node gPool2p28_pool28_part_0254
    gPool2p28_pool28_part_0509)

/-- Generated certificate root. -/
noncomputable def pool28 : BasePool := gPool2p28_pool28_part_0510

theorem pool28_ok : poolValid 17 23 dirs17 dirs23 pool28 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
