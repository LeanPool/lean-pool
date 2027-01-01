/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p7 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool7` for the quad geo pool2p7 case. -/
noncomputable abbrev gPool2p7_pool7_part_0000 : BasePool := (.leaf ⟨((935, 5780, -340), (-5644, 833,
    -1360), (-1292, 544, 5695)), 1, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0001 : BasePool := (.leaf ⟨((-1921, -1360, -5372), (-2720,
    5185, -340),
    (4828, 2380, -2329)), 2, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0002 : BasePool := (.node gPool2p7_pool7_part_0000
    gPool2p7_pool7_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0003 : BasePool := (.leaf ⟨((2465, 4760, 2380), (952,
    -2975,
    4964),
    (5236, -1700, -2023)), 2, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0004 : BasePool := (.leaf ⟨((2465, 5236, -952), (-2380,
    2023,
    4964), (4760,
    -1700, 2975)), 3, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0005 : BasePool := (.node gPool2p7_pool7_part_0003
    gPool2p7_pool7_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0006 : BasePool := (.node gPool2p7_pool7_part_0002
    gPool2p7_pool7_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0007 : BasePool := (.leaf ⟨((385, 3460, 4720), (380, -4735,
    3440),
    (5840, 80, -535)), 1, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0008 : BasePool := (.leaf ⟨((2905, 3460, 3740), (-4660,
    3545,
    340), (-2060,
    -3140, 4505)), 2, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0009 : BasePool := (.node gPool2p7_pool7_part_0007
    gPool2p7_pool7_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0010 : BasePool := (.leaf ⟨((-1535, -5660, -80), (-3196,
    935,
    -4828), (4672,
    -1220, -3329)), 1, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0011 : BasePool := (.leaf ⟨((2497, -5120, 1396), (-1040,
    -1985, -5420), (5204,
    2060, -1753)), 1, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0012 : BasePool := (.node gPool2p7_pool7_part_0010
    gPool2p7_pool7_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0013 : BasePool := (.node gPool2p7_pool7_part_0009
    gPool2p7_pool7_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0014 : BasePool := (.node gPool2p7_pool7_part_0006
    gPool2p7_pool7_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0015 : BasePool := (.leaf ⟨((-289, 5000, -3052), (-952,
    2975, 4964), (5780, 740, 665)), 1, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0016 : BasePool := (.leaf ⟨((4735, -3440, -380), (-2720,
    -4097,
    3196), (-2140, -2404, -4903)), 1, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0017 : BasePool := (.node gPool2p7_pool7_part_0015
    gPool2p7_pool7_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0018 : BasePool := (.leaf ⟨((-4631, 2992, 2000), (-2480,
    -5015, 1760), (2608, 544, 5225)), 2, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0019 : BasePool := (.leaf ⟨((-919, -4960, 2992), (5792,
    -745,
    544), (-80, 3040, 5015)), 2, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0020 : BasePool := (.node gPool2p7_pool7_part_0018
    gPool2p7_pool7_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0021 : BasePool := (.node gPool2p7_pool7_part_0017
    gPool2p7_pool7_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0022 : BasePool := (.leaf ⟨((-2135, -5000, -2200), (5320,
    -1367, -2056), (1240, -2744, 5033)), 2, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0023 : BasePool := (.leaf ⟨((-3565, 2530, 3910), (-4370,
    -115,
    -3910), (-1610, -5290, 1955)), 4, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0024 : BasePool := (.node gPool2p7_pool7_part_0022
    gPool2p7_pool7_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0025 : BasePool := (.leaf ⟨((-4071, -828, -4140), (-4140,
    -345, 4140), (-828, 5796, -345)), 0, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0026 : BasePool := (.leaf ⟨((-865, 3560, -4580), (1720,
    -4265,
    -3640), (-5540, -1880, -415)), 2, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0027 : BasePool := (.node gPool2p7_pool7_part_0025
    gPool2p7_pool7_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0028 : BasePool := (.node gPool2p7_pool7_part_0024
    gPool2p7_pool7_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0029 : BasePool := (.node gPool2p7_pool7_part_0021
    gPool2p7_pool7_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0030 : BasePool := (.node gPool2p7_pool7_part_0014
    gPool2p7_pool7_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0031 : BasePool := (.leaf ⟨((1965,
    1530, -5310), (-4770, 3315, -810), (2790, 4590, 2355)), 0, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0032 : BasePool := (.leaf ⟨((3689, 4352,
    -1360), (-4352, 2839, -2720), (-1360, 2720, 5015)), 1, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0033 : BasePool := (.node gPool2p7_pool7_part_0031
    gPool2p7_pool7_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0034 : BasePool := (.leaf ⟨((1491, -162,
    5670), (-162, 5859, 210), (-5670, -210, 1485)), 0, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0035 : BasePool := (.leaf ⟨((2835, 810, 5070),
    (3978, 3315, -2754), (-3246, 4770, 1053)), 0, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0036 : BasePool := (.node gPool2p7_pool7_part_0034
    gPool2p7_pool7_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0037 : BasePool := (.node gPool2p7_pool7_part_0033
    gPool2p7_pool7_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0038 : BasePool := (.leaf ⟨((-2349,
    -4218, -3330), (4218, -3699, 1710), (-3330, -1710, 4515)), 0, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0039 : BasePool := (.leaf ⟨((5085, 2910,
    270), (2370, -3789, -3798), (-1710, 3402, -4461)), 0, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0040 : BasePool := (.node gPool2p7_pool7_part_0038
    gPool2p7_pool7_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0041 : BasePool := (.leaf ⟨((-1005, -54,
    -5778), (3510, 4653, -654), (4590, -3570, -765)), 0, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0042 : BasePool := (.leaf ⟨((-2585, 3580, 3860),
    (-4988, -3041, -520), (1684, -3512, 4385)), 2, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0043 : BasePool := (.node gPool2p7_pool7_part_0041
    gPool2p7_pool7_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0044 : BasePool := (.node gPool2p7_pool7_part_0040
    gPool2p7_pool7_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0045 : BasePool := (.node gPool2p7_pool7_part_0037
    gPool2p7_pool7_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0046 : BasePool := (.leaf ⟨((-4441, -380, 3812), (-2012,
    -4735, -2816), (3260, -3440, 3455)), 3, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0047 : BasePool := (.leaf ⟨((5375, -1904, -1372), (-2240,
    -5185, -1580), (-700, 1972, -5479)), 3, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0048 : BasePool := (.node gPool2p7_pool7_part_0046
    gPool2p7_pool7_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0049 : BasePool := (.leaf ⟨((-5705, -1192, -656), (-1240,
    5719, 392), (560, 520, -5815)), 3, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0050 : BasePool := (.leaf ⟨((-1831, 892, 5500), (-2980,
    4735,
    -1760), (-4708, -3344, -1025)), 4, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0051 : BasePool := (.node gPool2p7_pool7_part_0049
    gPool2p7_pool7_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0052 : BasePool := (.node gPool2p7_pool7_part_0048
    gPool2p7_pool7_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0053 : BasePool := (.leaf ⟨((-765, -5610, 1530), (-3570,
    -765,
    -4590), (4590, -1530, -3315)), 0, 0, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0054 : BasePool := (.leaf ⟨((-3213, 4590, -1734), (3570,
    765,
    -4590), (-3366, -3570, -3213)), 0, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0055 : BasePool := (.node gPool2p7_pool7_part_0053
    gPool2p7_pool7_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0056 : BasePool := (.leaf ⟨((-935, 5380, 2140), (-340,
    -2215,
    5420), (5780, 740, 665)), 1, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0057 : BasePool := (.leaf ⟨((-2835, 3690, -3570), (-2910,
    2205, 4590), (4230, 3990, 765)), 0, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0058 : BasePool := (.node gPool2p7_pool7_part_0056
    gPool2p7_pool7_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0059 : BasePool := (.node gPool2p7_pool7_part_0055
    gPool2p7_pool7_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0060 : BasePool := (.node gPool2p7_pool7_part_0052
    gPool2p7_pool7_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0061 : BasePool := (.node gPool2p7_pool7_part_0045
    gPool2p7_pool7_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0062 : BasePool := (.node gPool2p7_pool7_part_0030
    gPool2p7_pool7_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0063 : BasePool := (.leaf ⟨((-1955, 3910, 3910), (4462,
    3565,
    -1334), (-3266,
    2530, -4163)), 1, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0064 : BasePool := (.leaf ⟨((765, -2142, 5406), (3570,
    -4131,
    -2142), (4590, 3570,
    765)), 0, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0065 : BasePool := (.node gPool2p7_pool7_part_0063
    gPool2p7_pool7_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0066 : BasePool := (.leaf ⟨((4995, -1290, 2790), (990,
    5715,
    870), (-2910, -270,
    5085)), 0, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0067 : BasePool := (.leaf ⟨((-4895, 1540, -2840), (-3140,
    -1055, 4840), (760, 5560, 1705)),
    1, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0068 : BasePool := (.node gPool2p7_pool7_part_0066
    gPool2p7_pool7_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0069 : BasePool := (.node gPool2p7_pool7_part_0065
    gPool2p7_pool7_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0070 : BasePool := (.leaf ⟨((4131, -2142, 3570), (-4158,
    -1869, 3690), (-210,
    -5130, -2835)), 0, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0071 : BasePool := (.leaf ⟨((-3315, 4590, -1530), (-4302,
    -3645, -1614), (-2214,
    210, 5427)), 0, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0072 : BasePool := (.node gPool2p7_pool7_part_0070
    gPool2p7_pool7_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0073 : BasePool := (.leaf ⟨((353, -4504, 3740), (1496,
    -3553,
    -4420), (5660,
    1220, 935)), 1, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0074 : BasePool := (.leaf ⟨((551, -5332, 2380), (2900,
    -1825,
    -4760), (5068, 1624,
    2465)), 2, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0075 : BasePool := (.node gPool2p7_pool7_part_0073
    gPool2p7_pool7_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0076 : BasePool := (.node gPool2p7_pool7_part_0072
    gPool2p7_pool7_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0077 : BasePool := (.node gPool2p7_pool7_part_0069
    gPool2p7_pool7_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0078 : BasePool := (.leaf ⟨((-4865, -2480, -2140), (-1568,
    -1601,
    5420), (-2876, 5068, 665)), 2, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0079 : BasePool := (.leaf ⟨((-2465, 3080, -4340), (4760,
    -863,
    -3316),
    (-2380, -4916, -2137)), 3, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0080 : BasePool := (.node gPool2p7_pool7_part_0078
    gPool2p7_pool7_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0081 : BasePool := (.leaf ⟨((115, -2530, 5290), (4370,
    3565,
    1610), (-3910, 3910, 1955)), 3, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0082 : BasePool := (.leaf ⟨((-345, 828, -5796), (4140,
    -4071,
    -828),
    (-4140, -4140, -345)), 0, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0083 : BasePool := (.node gPool2p7_pool7_part_0081
    gPool2p7_pool7_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0084 : BasePool := (.node gPool2p7_pool7_part_0080
    gPool2p7_pool7_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0085 : BasePool := (.leaf ⟨((935, 3740, 4420), (340, -4505,
    3740), (5780, -340, -935)), 2, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0086 : BasePool := (.leaf ⟨((-115, -2530, -5290), (5750,
    989,
    -598),
    (1150, -5198, 2461)), 1, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0087 : BasePool := (.node gPool2p7_pool7_part_0085
    gPool2p7_pool7_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0088 : BasePool := (.leaf ⟨((-115, 3910, 4370), (-1150,
    -4301,
    3818),
    (5750, -782, 851)), 3, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0089 : BasePool := (.leaf ⟨((-3145, 4624, 1768), (-1360,
    1207,
    -5576), (-4760,
    -3400, 425)), 4, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0090 : BasePool := (.node gPool2p7_pool7_part_0088
    gPool2p7_pool7_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0091 : BasePool := (.node gPool2p7_pool7_part_0087
    gPool2p7_pool7_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0092 : BasePool := (.node gPool2p7_pool7_part_0084
    gPool2p7_pool7_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0093 : BasePool := (.node gPool2p7_pool7_part_0077
    gPool2p7_pool7_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0094 : BasePool := (.leaf ⟨((5405, 1610, -1610),
    (2254, -3197, 4370), (322, -4646, -3565)), 2, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0095 : BasePool := (.leaf ⟨((-1683, 306, -5610), (-5406,
    -1683, 1530), (-1530, 5610, 765)), 0, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0096 : BasePool := (.node gPool2p7_pool7_part_0094
    gPool2p7_pool7_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0097 : BasePool := (.leaf ⟨((675, -1950, 5490), (3510,
    -4275, -1950), (4650, 3510, 675)), 0, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0098 : BasePool := (.leaf ⟨((-1955, -1610, 5290), (5474,
    -1357,
    1610), (782, 5474, 1955)), 1, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0099 : BasePool := (.node gPool2p7_pool7_part_0097
    gPool2p7_pool7_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0100 : BasePool := (.node gPool2p7_pool7_part_0096
    gPool2p7_pool7_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0101 : BasePool := (.leaf ⟨((2329, 5372, -340), (-4828,
    1921, -2720), (-2380, 1360, 5185)), 4, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0102 : BasePool := (.leaf ⟨((-1485, -210, -5670), (4410,
    3645,
    -1290), (3570, -4590, -765)), 0, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0103 : BasePool := (.node gPool2p7_pool7_part_0101
    gPool2p7_pool7_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0104 : BasePool := (.leaf ⟨((833, 1360, -5644), (-544,
    5695,
    1292), (5780, 340, 935)), 3, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0105 : BasePool := (.leaf ⟨((-1207, 3400, -4624), (5576,
    -425,
    -1768),
    (-1360, -4760, -3145)), 3, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0106 : BasePool := (.node gPool2p7_pool7_part_0104
    gPool2p7_pool7_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0107 : BasePool := (.node gPool2p7_pool7_part_0103
    gPool2p7_pool7_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0108 : BasePool := (.node gPool2p7_pool7_part_0100
    gPool2p7_pool7_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0109 : BasePool := (.leaf ⟨((3213, -3570, -3366),
    (4590, 765, 3570), (-1734, -4590, 3213)), 0, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0110 : BasePool := (.leaf ⟨((935, 340, -5780), (-1292,
    -5695, -544), (-5644, 1360, -833)), 4, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0111 : BasePool := (.node gPool2p7_pool7_part_0109
    gPool2p7_pool7_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0112 : BasePool := (.leaf ⟨((4301, 3082, -2530), (-782,
    4301, 3910), (3910, -2530, 3565)), 3, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0113 : BasePool := (.leaf ⟨((-5695, -1360, -340), (544,
    -833,
    -5780), (1292, -5644, 935)), 1, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0114 : BasePool := (.node gPool2p7_pool7_part_0112
    gPool2p7_pool7_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0115 : BasePool := (.node gPool2p7_pool7_part_0111
    gPool2p7_pool7_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0116 : BasePool := (.leaf ⟨((-935, 340, -5780), (5780,
    -289, -952), (-340, -5848, -289)), 1, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0117 : BasePool := (.leaf ⟨((-415, -1820, 5560), (-5660,
    1535,
    80), (-1480, -5360, -1865)), 4, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0118 : BasePool := (.node gPool2p7_pool7_part_0116
    gPool2p7_pool7_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0119 : BasePool := (.leaf ⟨((425, -1768, 5576), (4760,
    -3145,
    -1360), (3400, 4624, 1207)), 1, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0120 : BasePool := (.leaf ⟨((-935, -1292, 5644), (-340,
    -5695,
    -1360),
    (5780, -544, 833)), 1, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0121 : BasePool := (.node gPool2p7_pool7_part_0119
    gPool2p7_pool7_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0122 : BasePool := (.node gPool2p7_pool7_part_0118
    gPool2p7_pool7_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0123 : BasePool := (.node gPool2p7_pool7_part_0115
    gPool2p7_pool7_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0124 : BasePool := (.node gPool2p7_pool7_part_0108
    gPool2p7_pool7_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0125 : BasePool := (.node gPool2p7_pool7_part_0093
    gPool2p7_pool7_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0126 : BasePool := (.node gPool2p7_pool7_part_0062
    gPool2p7_pool7_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0127 : BasePool := (.leaf ⟨((-2975, 4964, 952), (-1700,
    -2023,
    5236), (4760, 2380, 2465)), 3, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0128 : BasePool := (.leaf ⟨((-4275, -2490, 3150), (3462,
    45,
    4734), (-2034, 5310, 1437)), 0, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0129 : BasePool := (.node gPool2p7_pool7_part_0127
    gPool2p7_pool7_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0130 : BasePool := (.leaf ⟨((-2835, -3690, 3570), (5130,
    -1869, 2142), (-210, 4158, 4131)), 0, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0131 : BasePool := (.leaf ⟨((-5085, 978, -2754), (2910,
    2205,
    -4590), (270, -5346, -2397)), 0, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0132 : BasePool := (.node gPool2p7_pool7_part_0130
    gPool2p7_pool7_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0133 : BasePool := (.node gPool2p7_pool7_part_0129
    gPool2p7_pool7_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0134 : BasePool := (.leaf ⟨((-3315, 4302, 2214), (-4590,
    -3645, 210), (1530, -1614, 5427)), 0, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0135 : BasePool := (.leaf ⟨((4385, -3880, -340), (-3560,
    -3785, -2720), (1580, 2240, -5185)), 1, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0136 : BasePool := (.node gPool2p7_pool7_part_0134
    gPool2p7_pool7_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0137 : BasePool := (.leaf ⟨((-573, 1386, 5670), (-5670,
    -1485,
    -210), (1386, -5502, 1485)), 0, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0138 : BasePool := (.leaf ⟨((2637, 2166, -4770), (870,
    5085,
    2790), (5166, -1962, 1965)), 0, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0139 : BasePool := (.node gPool2p7_pool7_part_0137
    gPool2p7_pool7_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0140 : BasePool := (.node gPool2p7_pool7_part_0136
    gPool2p7_pool7_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0141 : BasePool := (.node gPool2p7_pool7_part_0133
    gPool2p7_pool7_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0142 : BasePool := (.leaf ⟨((5715, 870, -990), (1194,
    -5283,
    2250), (-558, -2394, -5325)), 0, 1,
    11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0143 : BasePool := (.leaf ⟨((3987, -2250, -3666), (-3834,
    -4125, -1638), (-1950, 3510, -4275)), 0, 3, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0144 : BasePool := (.node gPool2p7_pool7_part_0142
    gPool2p7_pool7_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0145 : BasePool := (.leaf ⟨((-4461, 1710, -3402), (270,
    -5085,
    -2910), (-3798, -2370, 3789)), 0, 3,
    11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0146 : BasePool := (.leaf ⟨((4653, -654, 3510), (3570, 765,
    -4590), (54, 5778, 1005)), 0, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0147 : BasePool := (.node gPool2p7_pool7_part_0145
    gPool2p7_pool7_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0148 : BasePool := (.node gPool2p7_pool7_part_0144
    gPool2p7_pool7_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0149 : BasePool := (.leaf ⟨((2205, 426, -5418), (3990,
    3843,
    1926), (3690, -4410, 1155)), 0, 6, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0150 : BasePool := (.leaf ⟨((765, 990, -5730), (-5610,
    -1395,
    -990), (-1530, 5610, 765)), 0, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0151 : BasePool := (.node gPool2p7_pool7_part_0149
    gPool2p7_pool7_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0152 : BasePool := (.leaf ⟨((2335, -1220, -5240), (3260,
    4865,
    320), (4280, -3040, 2615)), 1, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0153 : BasePool := (.leaf ⟨((-3815, 1540, 4180), (4180,
    -665,
    4060), (1540, 5620, -665)), 1, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0154 : BasePool := (.node gPool2p7_pool7_part_0152
    gPool2p7_pool7_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0155 : BasePool := (.node gPool2p7_pool7_part_0151
    gPool2p7_pool7_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0156 : BasePool := (.node gPool2p7_pool7_part_0148
    gPool2p7_pool7_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0157 : BasePool := (.node gPool2p7_pool7_part_0141
    gPool2p7_pool7_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0158 : BasePool := (.leaf ⟨((5015, -1360, -2720), (-80,
    5185,
    -2740), (3040, 2380,
    4415)), 2, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0159 : BasePool := (.leaf ⟨((-5665, 1480, -340), (1160,
    5065,
    2720), (980, 2560, -5185)), 3,
    0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0160 : BasePool := (.node gPool2p7_pool7_part_0158
    gPool2p7_pool7_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0161 : BasePool := (.leaf ⟨((-985, 1180, 5660), (140,
    -5735,
    1220), (5780, 340, 935)), 3, 0,
    16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0162 : BasePool := (.leaf ⟨((5185, -1360, -2380), (-2320,
    535,
    -5360), (1460, 5680, -65)), 4, 0, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0163 : BasePool := (.node gPool2p7_pool7_part_0161
    gPool2p7_pool7_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0164 : BasePool := (.node gPool2p7_pool7_part_0160
    gPool2p7_pool7_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0165 : BasePool := (.leaf ⟨((-45, -1710, 5610), (-2754,
    -4947,
    -1530), (5178, -2646, -765)),
    0, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0166 : BasePool := (.leaf ⟨((1965, 4770, -2790), (5166,
    -2637,
    -870), (-1962, -2166, -5085)), 0, 1,
    11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0167 : BasePool := (.node gPool2p7_pool7_part_0165
    gPool2p7_pool7_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0168 : BasePool := (.leaf ⟨((3651, -4230, -1782), (810,
    2835,
    -5070), (4518, 2910, 2349)), 0, 2,
    5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0169 : BasePool := (.leaf ⟨((-5859, 210, -162), (210, 1485,
    -5670), (-162, -5670, -1491)), 0, 2, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0170 : BasePool := (.node gPool2p7_pool7_part_0168
    gPool2p7_pool7_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0171 : BasePool := (.node gPool2p7_pool7_part_0167
    gPool2p7_pool7_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0172 : BasePool := (.node gPool2p7_pool7_part_0164
    gPool2p7_pool7_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0173 : BasePool := (.leaf ⟨((-5373, 1950, 1314), (-1614,
    -675,
    -5598), (-1710,
    -5490, 1155)), 0, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0174 : BasePool := (.leaf ⟨((2349, 2910, 4518), (5070,
    -2835,
    -810), (1782, 4230,
    -3651)), 0, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0175 : BasePool := (.node gPool2p7_pool7_part_0173
    gPool2p7_pool7_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0176 : BasePool := (.leaf ⟨((-5085, -2790, -870), (-1962,
    1965, 5166), (-2166,
    4770, -2637)), 0, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0177 : BasePool := (.leaf ⟨((4557, -1926, -3150), (3690,
    2205,
    3990), (-126, -5082,
    2925)), 0, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0178 : BasePool := (.node gPool2p7_pool7_part_0176
    gPool2p7_pool7_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0179 : BasePool := (.node gPool2p7_pool7_part_0175
    gPool2p7_pool7_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0180 : BasePool := (.leaf ⟨((-1683, -306, 5610), (5490,
    1155,
    1710), (-1194,
    5742, -45)), 0, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0181 : BasePool := (.leaf ⟨((2019, 1458, 5310), (3042,
    4419,
    -2370), (-4590, 3570,
    765)), 0, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0182 : BasePool := (.node gPool2p7_pool7_part_0180
    gPool2p7_pool7_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0183 : BasePool := (.leaf ⟨((4275, -2754, -2922), (-3150,
    -4947, 54), (-2490, 1530,
    -5085)), 0, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0184 : BasePool := (.leaf ⟨((-4275, 4014, 102), (450, 627,
    -5814), (-3990, -4230, -765)),
    0, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0185 : BasePool := (.node gPool2p7_pool7_part_0183
    gPool2p7_pool7_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0186 : BasePool := (.node gPool2p7_pool7_part_0182
    gPool2p7_pool7_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0187 : BasePool := (.node gPool2p7_pool7_part_0179
    gPool2p7_pool7_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0188 : BasePool := (.node gPool2p7_pool7_part_0172
    gPool2p7_pool7_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0189 : BasePool := (.node gPool2p7_pool7_part_0157
    gPool2p7_pool7_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0190 : BasePool := (.leaf ⟨((-1965, 18, -5526), (5490, 675,
    -1950), (630, -5826, -243)), 0, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0191 : BasePool := (.leaf ⟨((2205, -1926, 5082), (3690,
    4557,
    126),
    (-3990, 3150, 2925)), 0, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0192 : BasePool := (.node gPool2p7_pool7_part_0190
    gPool2p7_pool7_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0193 : BasePool := (.leaf ⟨((4415, -2380, -3040), (532,
    -4199,
    4060), (-3824, -3332, -2945)), 1, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0194 : BasePool := (.leaf ⟨((-919, -2992, -4960), (-80,
    -5015,
    3040), (-5792, 544, 745)), 1, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0195 : BasePool := (.node gPool2p7_pool7_part_0193
    gPool2p7_pool7_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0196 : BasePool := (.node gPool2p7_pool7_part_0192
    gPool2p7_pool7_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0197 : BasePool := (.leaf ⟨((4777, 3400, 136), (1480,
    -1865, -5360), (-3064, 4400, -2377)), 1, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0198 : BasePool := (.leaf ⟨((1535, 1760, -5380), (80, 5567,
    1844), (5660, -556, 1433)), 1, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0199 : BasePool := (.node gPool2p7_pool7_part_0197
    gPool2p7_pool7_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0200 : BasePool := (.leaf ⟨((5665, -980, -1160), (-980,
    1063,
    -5684), (1160, 5684, 863)), 1, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0201 : BasePool := (.leaf ⟨((2879, 5072, -620), (4960,
    -2945,
    -1060),
    (-1228, -4, -5735)), 2, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0202 : BasePool := (.node gPool2p7_pool7_part_0200
    gPool2p7_pool7_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0203 : BasePool := (.node gPool2p7_pool7_part_0199
    gPool2p7_pool7_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0204 : BasePool := (.node gPool2p7_pool7_part_0196
    gPool2p7_pool7_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0205 : BasePool := (.leaf ⟨((3871, 4228, -1240),
    (3460, -1895, 4340), (2728, -3596, -3745)), 2, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0206 : BasePool := (.leaf ⟨((-833, -2240, -5356),
    (-1360, -5185, 2380), (-5644, 1580, 217)), 2, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0207 : BasePool := (.node gPool2p7_pool7_part_0205
    gPool2p7_pool7_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0208 : BasePool := (.leaf ⟨((5705, -1240,
    -560), (1192, 5719, -520), (656, 392, 5815)), 2, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0209 : BasePool := (.leaf ⟨((535, 2320, 5360), (3728,
    -4279, 1480), (4496, 3272, -1865)), 2, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0210 : BasePool := (.node gPool2p7_pool7_part_0208
    gPool2p7_pool7_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0211 : BasePool := (.node gPool2p7_pool7_part_0207
    gPool2p7_pool7_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0212 : BasePool := (.leaf ⟨((-5695, 884,
    -1088), (940, 5785, -220), (1040, -388, -5759)), 2, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0213 : BasePool := (.leaf ⟨((535, 2320, 5360),
    (-5360, -1943, 1376), (2320, -5024, 1943)), 2, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0214 : BasePool := (.node gPool2p7_pool7_part_0212
    gPool2p7_pool7_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0215 : BasePool := (.leaf ⟨((-4385, -2900,
    2600), (-1580, 4903, 2804), (-3560, 1396, -4447)), 2, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0216 : BasePool := (.leaf ⟨((3455, 2816, -3812),
    (-3440, 4735, 380), (3260, 2012, 4441)), 2, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0217 : BasePool := (.node gPool2p7_pool7_part_0215
    gPool2p7_pool7_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0218 : BasePool := (.node gPool2p7_pool7_part_0214
    gPool2p7_pool7_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0219 : BasePool := (.node gPool2p7_pool7_part_0211
    gPool2p7_pool7_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0220 : BasePool := (.node gPool2p7_pool7_part_0204
    gPool2p7_pool7_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0221 : BasePool := (.leaf ⟨((4135, -3740, 1820), (4100,
    4097,
    -896), (-700, 1904, 5503)), 2, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0222 : BasePool := (.leaf ⟨((385,
    -3200, -4900), (-2000, 4543, -3124), (5500, 1876, -793)), 2, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0223 : BasePool := (.node gPool2p7_pool7_part_0221
    gPool2p7_pool7_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0224 : BasePool := (.leaf ⟨((2615, -1600, -5000), (-320,
    5527,
    -1936), (5240, 1136, 2377)), 2, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0225 : BasePool := (.leaf ⟨((-865, -100, 5800), (100, 5863,
    116), (-5800, 116, -863)), 2, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0226 : BasePool := (.node gPool2p7_pool7_part_0224
    gPool2p7_pool7_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0227 : BasePool := (.node gPool2p7_pool7_part_0223
    gPool2p7_pool7_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0228 : BasePool := (.leaf ⟨((-65, 1312, -5716), (5680,
    -1409,
    -388), (-1460, -5540, -1255)), 2, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0229 : BasePool := (.leaf ⟨((4895, -2840, -1540), (2056,
    4895,
    -2492), (2492, 1540, 5081)), 3, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0230 : BasePool := (.node gPool2p7_pool7_part_0228
    gPool2p7_pool7_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0231 : BasePool := (.leaf ⟨((-1433, -2980, -4844), (-700,
    -4865, 3200), (-5644, 1360, 833)), 3, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0232 : BasePool := (.leaf ⟨((-793, 5500, -1876), (-4900,
    385,
    3200), (3124, 2000, 4543)), 3, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0233 : BasePool := (.node gPool2p7_pool7_part_0231
    gPool2p7_pool7_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0234 : BasePool := (.node gPool2p7_pool7_part_0230
    gPool2p7_pool7_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0235 : BasePool := (.node gPool2p7_pool7_part_0227
    gPool2p7_pool7_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0236 : BasePool := (.leaf ⟨((-2777, -5164, -140), (4564,
    -2527, 2680), (-2420, 1160, 5215)), 3, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0237 : BasePool := (.leaf ⟨((-1855, 5488, -916), (3040,
    191,
    -5012), (-4660, -2060, -2905)), 3, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0238 : BasePool := (.node gPool2p7_pool7_part_0236
    gPool2p7_pool7_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0239 : BasePool := (.leaf ⟨((1825, -1624, 5332), (4760,
    -2465,
    -2380), (2900, 5068, 551)), 3, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0240 : BasePool := (.leaf ⟨((2431, -2992, -4420), (-1600,
    4225, -3740), (5092, 2756, 935)), 4, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0241 : BasePool := (.node gPool2p7_pool7_part_0239
    gPool2p7_pool7_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0242 : BasePool := (.node gPool2p7_pool7_part_0238
    gPool2p7_pool7_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0243 : BasePool := (.leaf ⟨((-5705, 560, -1240), (1328,
    1129,
    -5600), (-296, -5728, -1225)), 4, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0244 : BasePool := (.leaf ⟨((-3383, -544, 4760), (4256,
    -3017,
    2680), (2200, 5000, 2135)), 4, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0245 : BasePool := (.node gPool2p7_pool7_part_0243
    gPool2p7_pool7_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0246 : BasePool := (.leaf ⟨((-4297, -2240, 3304), (-2240,
    -2665, -4720), (3304, -4720, 1097)), 4, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0247 : BasePool := (.leaf ⟨((4505, 3460, -1460), (3196,
    -2335,
    4328), (1972, -4120, -3679)), 4, 2, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0248 : BasePool := (.node gPool2p7_pool7_part_0246
    gPool2p7_pool7_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0249 : BasePool := (.node gPool2p7_pool7_part_0245
    gPool2p7_pool7_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0250 : BasePool := (.node gPool2p7_pool7_part_0242
    gPool2p7_pool7_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0251 : BasePool := (.node gPool2p7_pool7_part_0235
    gPool2p7_pool7_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0252 : BasePool := (.node gPool2p7_pool7_part_0220
    gPool2p7_pool7_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0253 : BasePool := (.node gPool2p7_pool7_part_0189
    gPool2p7_pool7_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0254 : BasePool := (.node gPool2p7_pool7_part_0126
    gPool2p7_pool7_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0255 : BasePool := (.leaf ⟨((3553, -3400, -3196),
    (-3400, 865, -4700), (3196, 4700, -1447)), 4, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0256 : BasePool := (.leaf ⟨((-5527, -1040, -1664),
    (-1040, -2665, 5120), (-1664, 5120, 2327)), 4, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0257 : BasePool := (.node gPool2p7_pool7_part_0255
    gPool2p7_pool7_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0258 : BasePool := (.leaf ⟨((4735, 1760,
    -2980), (3344, -1025, 4708), (892, -5500, -1831)), 4, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0259 : BasePool := (.leaf ⟨((-4415, 1844,
    3392), (3860, 2215, 3820), (-80, 5108, -2881)), 4, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0260 : BasePool := (.node gPool2p7_pool7_part_0258
    gPool2p7_pool7_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0261 : BasePool := (.node gPool2p7_pool7_part_0257
    gPool2p7_pool7_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0262 : BasePool := (.leaf ⟨((-1985,
    -4720, -2860), (4960, -193, -3124), (2420, -3476, 4057)), 4, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0263 : BasePool := (.leaf ⟨((-745, 544,
    -5792), (3040, 5015, 80), (4960, -2992, -919)), 4, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0264 : BasePool := (.node gPool2p7_pool7_part_0262
    gPool2p7_pool7_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0265 : BasePool := (.leaf ⟨((-415, 5416,
    2212), (5560, 1055, -1540), (-1820, 1988, -5209)), 4, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0266 : BasePool := (.leaf ⟨((-1955, 3910,
    -3910), (3910, -1955, -3910), (-3910, -3910, -1955)), 2, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0267 : BasePool := (.node gPool2p7_pool7_part_0265
    gPool2p7_pool7_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0268 : BasePool := (.node gPool2p7_pool7_part_0264
    gPool2p7_pool7_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0269 : BasePool := (.node gPool2p7_pool7_part_0261
    gPool2p7_pool7_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0270 : BasePool := (.leaf ⟨((-765, -1530, 5610), (-4590,
    -3315, -1530), (3570, -4590, -765)), 0, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0271 : BasePool := (.leaf ⟨((1955, 3910, -3910), (782,
    -4301,
    -3910), (-5474, 782, -1955)), 3, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0272 : BasePool := (.node gPool2p7_pool7_part_0270
    gPool2p7_pool7_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0273 : BasePool := (.leaf ⟨((-3519, -4692, 0), (4140,
    -3105,
    2760), (-2208, 1656, 5175)), 0, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0274 : BasePool := (.leaf ⟨((425,
    -4760, 3400), (1768, -3145, -4624), (5576, 1360, 1207)), 4, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0275 : BasePool := (.node gPool2p7_pool7_part_0273
    gPool2p7_pool7_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0276 : BasePool := (.node gPool2p7_pool7_part_0272
    gPool2p7_pool7_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0277 : BasePool := (.leaf ⟨((345, -4140, 4140), (-828,
    4071,
    4140), (-5796, -828, -345)), 0, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0278 : BasePool := (.leaf ⟨((-765,
    3570, -4590), (-5670, -1485, -210), (-1290, 4410, 3645)), 0, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0279 : BasePool := (.node gPool2p7_pool7_part_0277
    gPool2p7_pool7_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0280 : BasePool := (.leaf ⟨((-5287, -884, 2380), (-340,
    5695,
    1360), (-2516, 1088, -5185)), 4, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0281 : BasePool := (.leaf ⟨((2835, 5070, -810), (5130,
    -2835,
    210), (-210, -810, -5805)), 0, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0282 : BasePool := (.node gPool2p7_pool7_part_0280
    gPool2p7_pool7_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0283 : BasePool := (.node gPool2p7_pool7_part_0279
    gPool2p7_pool7_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0284 : BasePool := (.node gPool2p7_pool7_part_0276
    gPool2p7_pool7_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0285 : BasePool := (.node gPool2p7_pool7_part_0269
    gPool2p7_pool7_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0286 : BasePool := (.leaf ⟨((935, -4940, 3020), (-4420,
    -2585,
    -2860), (3740, -1820,
    -4135)), 3, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0287 : BasePool := (.leaf ⟨((243, -5526, 1950), (-630,
    -1965,
    -5490), (5826, 18, -675)),
    0, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0288 : BasePool := (.node gPool2p7_pool7_part_0286
    gPool2p7_pool7_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0289 : BasePool := (.leaf ⟨((3213, 3570, 3366), (3234,
    1485,
    -4662), (-3690, 4410,
    -1155)), 0, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0290 : BasePool := (.leaf ⟨((4797, -546, -3330), (1950,
    -4275,
    3510), (-2754, -3978,
    -3315)), 0, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0291 : BasePool := (.node gPool2p7_pool7_part_0289
    gPool2p7_pool7_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0292 : BasePool := (.node gPool2p7_pool7_part_0288
    gPool2p7_pool7_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0293 : BasePool := (.leaf ⟨((-5427, -2214, 210), (-1530,
    3315,
    -4590),
    (1614, -4302, -3645)), 0, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0294 : BasePool := (.leaf ⟨((4275, 2922, -2754), (-2490,
    5085,
    1530), (3150,
    54, 4947)), 0, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0295 : BasePool := (.node gPool2p7_pool7_part_0293
    gPool2p7_pool7_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0296 : BasePool := (.leaf ⟨((-1005, -1566, 5562), (4590,
    3213,
    1734), (-3510,
    4650, 675)), 0, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0297 : BasePool := (.leaf ⟨((-4995, -1458, 2706), (990,
    4125,
    4050), (-2910, 3906,
    -3267)), 0, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0298 : BasePool := (.node gPool2p7_pool7_part_0296
    gPool2p7_pool7_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0299 : BasePool := (.node gPool2p7_pool7_part_0295
    gPool2p7_pool7_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0300 : BasePool := (.node gPool2p7_pool7_part_0292
    gPool2p7_pool7_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0301 : BasePool := (.leaf ⟨((5159, 1388, 2420), (-980,
    5665,
    -1160), (-2612, 616, 5215)), 1, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0302 : BasePool := (.leaf ⟨((-865, -4580, 3560), (-4700,
    2663,
    2284),
    (-3400, -2516, -4063)), 3, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0303 : BasePool := (.node gPool2p7_pool7_part_0301
    gPool2p7_pool7_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0304 : BasePool := (.leaf ⟨((3785, 4312, -1216), (-3880,
    2359,
    -3712), (-2240, 3200, 4375)), 3, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0305 : BasePool := (.leaf ⟨((3871, -1240, -4228), (-2728,
    3745,
    -3596), (3460, 4340, 1895)), 4, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0306 : BasePool := (.node gPool2p7_pool7_part_0304
    gPool2p7_pool7_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0307 : BasePool := (.node gPool2p7_pool7_part_0303
    gPool2p7_pool7_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0308 : BasePool := (.leaf ⟨((-65, 5120, -2860),
    (-5680, -767, -1244), (-1460, 2756, 4967)), 4, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0309 : BasePool := (.leaf ⟨((1955, 3910, 3910),
    (-1610, -3565, 4370), (5290, -2530, -115)), 4, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0310 : BasePool := (.node gPool2p7_pool7_part_0308
    gPool2p7_pool7_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0311 : BasePool := (.leaf ⟨((5185, -340,
    -2720), (-340, 5695, -1360), (2720, 1360, 5015)), 3, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0312 : BasePool := (.leaf ⟨((345, -4140, 4140),
    (5796, -345, -828), (828, 4140, 4071)), 0, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0313 : BasePool := (.node gPool2p7_pool7_part_0311
    gPool2p7_pool7_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0314 : BasePool := (.node gPool2p7_pool7_part_0310
    gPool2p7_pool7_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0315 : BasePool := (.node gPool2p7_pool7_part_0307
    gPool2p7_pool7_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0316 : BasePool := (.node gPool2p7_pool7_part_0300
    gPool2p7_pool7_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0317 : BasePool := (.node gPool2p7_pool7_part_0285
    gPool2p7_pool7_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0318 : BasePool := (.leaf ⟨((3519, 4140, -2208), (-4692,
    3105,
    -1656), (0, 2760, 5175)), 0, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0319 : BasePool := (.leaf ⟨((-115, -3910, 4370), (-5290,
    1955,
    1610), (-2530, -3910, -3565)), 1, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0320 : BasePool := (.node gPool2p7_pool7_part_0318
    gPool2p7_pool7_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0321 : BasePool := (.leaf ⟨((765, -1530, 5610), (102, 5661,
    1530), (-5814, -102, 765)), 0, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0322 : BasePool := (.leaf ⟨((3565, 1610, 4370), (322, 5405,
    -2254), (-4646, 1610, 3197)), 4, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0323 : BasePool := (.node gPool2p7_pool7_part_0321
    gPool2p7_pool7_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0324 : BasePool := (.node gPool2p7_pool7_part_0320
    gPool2p7_pool7_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0325 : BasePool := (.leaf ⟨((5015, -2720, -1360), (2720,
    5185,
    -340), (1360, -340, 5695)), 3, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0326 : BasePool := (.leaf ⟨((-4077, 1290, 4014), (-2586,
    3645,
    -3798), (-3330, -4410, -1965)), 0, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0327 : BasePool := (.node gPool2p7_pool7_part_0325
    gPool2p7_pool7_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0328 : BasePool := (.leaf ⟨((-2355, -2790, -4590), (5310,
    -1965, -1530), (-810, -4770, 3315)), 0, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0329 : BasePool := (.leaf ⟨((2835, -5070, 810), (-5130,
    -2835,
    210), (210, -810, -5805)), 0, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0330 : BasePool := (.node gPool2p7_pool7_part_0328
    gPool2p7_pool7_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0331 : BasePool := (.node gPool2p7_pool7_part_0327
    gPool2p7_pool7_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0332 : BasePool := (.node gPool2p7_pool7_part_0324
    gPool2p7_pool7_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0333 : BasePool := (.leaf ⟨((115, -5750, 1150), (2530,
    -989,
    -5198), (5290, 598, 2461)), 1, 6, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0334 : BasePool := (.leaf ⟨((-2061, 5310, 1398), (-5490,
    -1965, -630), (-102, -1530, 5661)), 0, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0335 : BasePool := (.node gPool2p7_pool7_part_0333
    gPool2p7_pool7_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0336 : BasePool := (.leaf ⟨((-4001, 3700, -2168), (-268,
    -3175, -4924), (-4280, -3260, 2335)), 1, 2, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0337 : BasePool := (.leaf ⟨((-935, -340, -5780), (3740,
    -4505,
    -340), (-4420, -3740, 935)), 3, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0338 : BasePool := (.node gPool2p7_pool7_part_0336
    gPool2p7_pool7_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0339 : BasePool := (.node gPool2p7_pool7_part_0335
    gPool2p7_pool7_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0340 : BasePool := (.leaf ⟨((3105, 4692, 1656), (-4140,
    3519,
    -2208), (-2760, 0, 5175)), 0, 5, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0341 : BasePool := (.leaf ⟨((-1955, 3266, 4462), (-3910,
    -4163, 1334), (3910, -2530, 3565)), 3, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0342 : BasePool := (.node gPool2p7_pool7_part_0340
    gPool2p7_pool7_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0343 : BasePool := (.leaf ⟨((3315, -3978, -2754), (1530,
    4029,
    -3978), (4590, 1530, 3315)), 0, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0344 : BasePool := (.leaf ⟨((-5185, 1360, 2380), (2720,
    1921,
    4828), (340, 5372, -2329)), 4, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0345 : BasePool := (.node gPool2p7_pool7_part_0343
    gPool2p7_pool7_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0346 : BasePool := (.node gPool2p7_pool7_part_0342
    gPool2p7_pool7_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0347 : BasePool := (.node gPool2p7_pool7_part_0339
    gPool2p7_pool7_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0348 : BasePool := (.node gPool2p7_pool7_part_0332
    gPool2p7_pool7_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0349 : BasePool := (.leaf ⟨((4995, -2790, -1290), (2910,
    5085,
    270), (990, -870,
    5715)), 0, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0350 : BasePool := (.leaf ⟨((675, -4650, -3510), (-5490,
    675,
    -1950), (1950, 3510, -4275)),
    0, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0351 : BasePool := (.node gPool2p7_pool7_part_0349
    gPool2p7_pool7_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0352 : BasePool := (.leaf ⟨((-2975, 3740, -3400), (2788,
    4505,
    2516), (4216, -340, -4063)),
    4, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0353 : BasePool := (.leaf ⟨((4865, -2980, -1360), (-2140,
    -4735, 2720), (-2480, -1760, -5015)), 1,
    0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0354 : BasePool := (.node gPool2p7_pool7_part_0352
    gPool2p7_pool7_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0355 : BasePool := (.node gPool2p7_pool7_part_0351
    gPool2p7_pool7_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0356 : BasePool := (.leaf ⟨((-415, -5560, 1820), (1480,
    -1865,
    -5360), (5660, 80,
    1535)), 1, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0357 : BasePool := (.leaf ⟨((2585, 2980, -4340), (-3860,
    -2215, -3820), (-3580, 4540,
    985)), 4, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0358 : BasePool := (.node gPool2p7_pool7_part_0356
    gPool2p7_pool7_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0359 : BasePool := (.leaf ⟨((-765, -654, -5778), (3570,
    -4653,
    54), (-4590, -3510,
    1005)), 0, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0360 : BasePool := (.leaf ⟨((385, 4900, -3200), (-5500,
    -793,
    -1876), (-2000, 3124,
    4543)), 1, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0361 : BasePool := (.node gPool2p7_pool7_part_0359
    gPool2p7_pool7_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0362 : BasePool := (.node gPool2p7_pool7_part_0358
    gPool2p7_pool7_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0363 : BasePool := (.node gPool2p7_pool7_part_0355
    gPool2p7_pool7_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0364 : BasePool := (.leaf ⟨((1921, 4100, -3728), (4828,
    -3175,
    -1004), (-2720, -2740, -4415)), 3, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0365 : BasePool := (.leaf ⟨((-1025, 4400, 3740), (-352,
    -3839,
    4420), (5764, 548, 935)), 4, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0366 : BasePool := (.node gPool2p7_pool7_part_0364
    gPool2p7_pool7_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0367 : BasePool := (.leaf ⟨((3943, -124, 4340), (124,
    -5857,
    -280), (4340, 280, -3935)), 4, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0368 : BasePool := (.leaf ⟨((2215, -3820, 3860), (-5108,
    -2881, 80),
    (1844, -3392, -4415)), 4, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0369 : BasePool := (.node gPool2p7_pool7_part_0367
    gPool2p7_pool7_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0370 : BasePool := (.node gPool2p7_pool7_part_0366
    gPool2p7_pool7_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0371 : BasePool := (.leaf ⟨((-1225, 5600, -1240), (-3200,
    385, 4900), (4760, 1700, 2975)), 1, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0372 : BasePool := (.leaf ⟨((2585, -5180, -940), (5260,
    2585,
    220), (220, -940, 5785)), 3, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0373 : BasePool := (.node gPool2p7_pool7_part_0371
    gPool2p7_pool7_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0374 : BasePool := (.leaf ⟨((-985, -5660, -1180), (5780,
    -935,
    -340), (140, -1220, 5735)), 3, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0375 : BasePool := (.leaf ⟨((-3069, 3510, -3558), (1530,
    -3315,
    -4590), (-4758, -3330, 819)), 0, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0376 : BasePool := (.node gPool2p7_pool7_part_0374
    gPool2p7_pool7_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0377 : BasePool := (.node gPool2p7_pool7_part_0373
    gPool2p7_pool7_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0378 : BasePool := (.node gPool2p7_pool7_part_0370
    gPool2p7_pool7_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0379 : BasePool := (.node gPool2p7_pool7_part_0363
    gPool2p7_pool7_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0380 : BasePool := (.node gPool2p7_pool7_part_0348
    gPool2p7_pool7_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0381 : BasePool := (.node gPool2p7_pool7_part_0317
    gPool2p7_pool7_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0382 : BasePool := (.leaf ⟨((-1955, 3910, 3910), (3910,
    -1955,
    3910), (3910, 3910, -1955)), 1, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0383 : BasePool := (.leaf ⟨((5635, -230, 1610), (-230,
    5635,
    1610), (-1610, -1610, 5405)), 2, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0384 : BasePool := (.node gPool2p7_pool7_part_0382
    gPool2p7_pool7_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0385 : BasePool := (.leaf ⟨((-3565, 3910, 2530), (4462,
    1955,
    3266), (1334, 3910, -4163)), 4, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0386 : BasePool := (.leaf ⟨((-4301,
    3818, -1150), (782, -851, -5750), (-3910, -4370, 115)), 4, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0387 : BasePool := (.node gPool2p7_pool7_part_0385
    gPool2p7_pool7_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0388 : BasePool := (.node gPool2p7_pool7_part_0384
    gPool2p7_pool7_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0389 : BasePool := (.leaf ⟨((-3059, 1610, 4738), (4370,
    3565,
    1610), (-2438, 4370, -3059)), 3, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0390 : BasePool := (.leaf ⟨((3565,
    -4462, 1334), (-3910, -1955, 3910), (-2530, -3266, -4163)), 4, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0391 : BasePool := (.node gPool2p7_pool7_part_0389
    gPool2p7_pool7_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0392 : BasePool := (.leaf ⟨((2465, 5236, 952), (-2380,
    2023,
    -4964), (-4760, 1700, 2975)), 4, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0393 : BasePool := (.leaf ⟨((-1955, -4462, 3266), (-3910,
    3565, 2530), (-3910, -1334, -4163)), 4, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0394 : BasePool := (.node gPool2p7_pool7_part_0392
    gPool2p7_pool7_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0395 : BasePool := (.node gPool2p7_pool7_part_0391
    gPool2p7_pool7_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0396 : BasePool := (.node gPool2p7_pool7_part_0388
    gPool2p7_pool7_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0397 : BasePool := (.leaf ⟨((935, 5780, 340), (-5644, 833,
    1360), (1292, -544, 5695)), 2, 1, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0398 : BasePool := (.leaf ⟨((3145, -1360, 4760), (1360,
    -5185,
    -2380), (4760, 2380, -2465)), 4, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0399 : BasePool := (.node gPool2p7_pool7_part_0397
    gPool2p7_pool7_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0400 : BasePool := (.leaf ⟨((765, 4590, 3570), (-3570,
    3213,
    -3366), (-4590, -1734, 3213)), 0, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0401 : BasePool := (.leaf ⟨((-4301, 3818, 1150), (782,
    -851,
    5750), (3910, 4370, 115)), 3, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0402 : BasePool := (.node gPool2p7_pool7_part_0400
    gPool2p7_pool7_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0403 : BasePool := (.node gPool2p7_pool7_part_0399
    gPool2p7_pool7_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0404 : BasePool := (.leaf ⟨((-5185, 2720, 340), (1904,
    4097,
    -3740), (-1972, -3196, -4505)), 2, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0405 : BasePool := (.leaf ⟨((935, 3196, 4828), (-4420,
    3553,
    -1496), (-3740, -3400, 2975)), 4, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0406 : BasePool := (.node gPool2p7_pool7_part_0404
    gPool2p7_pool7_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0407 : BasePool := (.leaf ⟨((4301, -782, 3910), (3818,
    -851,
    -4370), (1150, 5750, -115)), 4, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0408 : BasePool := (.leaf ⟨((-765, -3570, -4590), (5670,
    -1485, 210), (-1290, -4410, 3645)), 0, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0409 : BasePool := (.node gPool2p7_pool7_part_0407
    gPool2p7_pool7_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0410 : BasePool := (.node gPool2p7_pool7_part_0406
    gPool2p7_pool7_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0411 : BasePool := (.node gPool2p7_pool7_part_0403
    gPool2p7_pool7_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0412 : BasePool := (.node gPool2p7_pool7_part_0396
    gPool2p7_pool7_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0413 : BasePool := (.leaf ⟨((2465, -4760, -2380), (-4760,
    -799, -3332), (2380, 3332,
    -4199)), 3, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0414 : BasePool := (.leaf ⟨((-4199, 3332, 2380), (3332,
    799,
    4760), (2380, 4760, -2465)),
    3, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0415 : BasePool := (.node gPool2p7_pool7_part_0413
    gPool2p7_pool7_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0416 : BasePool := (.leaf ⟨((-3785, 3560, 2720), (3880,
    4385,
    -340), (-2240, 1580, -5185)),
    4, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0417 : BasePool := (.leaf ⟨((4505, -1460, 3460), (3740,
    1255,
    -4340), (340, 5540, 1895)), 4, 0, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0418 : BasePool := (.node gPool2p7_pool7_part_0416
    gPool2p7_pool7_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0419 : BasePool := (.node gPool2p7_pool7_part_0415
    gPool2p7_pool7_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0420 : BasePool := (.leaf ⟨((2835, -2910, -4230), (3690,
    -2205, 3990), (-3570, -4590, 765)),
    0, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0421 : BasePool := (.leaf ⟨((-5815, 80, 760), (-560, -4415,
    -3820), (520, -3860, 4385)), 2, 0, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0422 : BasePool := (.node gPool2p7_pool7_part_0420
    gPool2p7_pool7_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0423 : BasePool := (.leaf ⟨((4505, -3460, -1460), (-340,
    1895,
    -5540), (3740, 4340, 1255)), 2, 0,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0424 : BasePool := (.leaf ⟨((4385, -3860, -520), (3820,
    4415,
    -560), (760, 80, 5815)), 3, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0425 : BasePool := (.node gPool2p7_pool7_part_0423
    gPool2p7_pool7_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0426 : BasePool := (.node gPool2p7_pool7_part_0422
    gPool2p7_pool7_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0427 : BasePool := (.node gPool2p7_pool7_part_0419
    gPool2p7_pool7_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0428 : BasePool := (.leaf ⟨((-2215, 4540, 2980), (3820,
    -985,
    4340), (3860, 3580, -2585)),
    4, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0429 : BasePool := (.leaf ⟨((1055, 5560, 1540), (-4840,
    1705,
    -2840), (-3140, -760, 4895)), 4, 0,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0430 : BasePool := (.node gPool2p7_pool7_part_0428
    gPool2p7_pool7_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0431 : BasePool := (.leaf ⟨((-5185, 2560, -980), (2720,
    5065,
    -1160), (340, -1480, -5665)), 4, 0,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0432 : BasePool := (.leaf ⟨((5805, 318, 774), (210, -5805,
    810), (810, -774, -5757)), 0, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0433 : BasePool := (.node gPool2p7_pool7_part_0431
    gPool2p7_pool7_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0434 : BasePool := (.node gPool2p7_pool7_part_0430
    gPool2p7_pool7_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0435 : BasePool := (.leaf ⟨((3785, -4480, 40), (1760, 1535,
    5380), (-4120, -3460, 2335)), 2, 0, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0436 : BasePool := (.leaf ⟨((1055, -3260, -4760), (-4540,
    -3455, 1360), (-3560, 3440, -3145)), 4, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0437 : BasePool := (.node gPool2p7_pool7_part_0435
    gPool2p7_pool7_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0438 : BasePool := (.leaf ⟨((-935, -5380, -2140), (340,
    -2215,
    5420), (-5780, 740, 665)), 4, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0439 : BasePool := (.leaf ⟨((-5185, -1580, -2240), (340,
    4385,
    -3880), (2720, -3560, -3785)), 4, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0440 : BasePool := (.node gPool2p7_pool7_part_0438
    gPool2p7_pool7_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0441 : BasePool := (.node gPool2p7_pool7_part_0437
    gPool2p7_pool7_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0442 : BasePool := (.node gPool2p7_pool7_part_0434
    gPool2p7_pool7_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0443 : BasePool := (.node gPool2p7_pool7_part_0427
    gPool2p7_pool7_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0444 : BasePool := (.node gPool2p7_pool7_part_0412
    gPool2p7_pool7_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0445 : BasePool := (.leaf ⟨((-4947, 2754, -1530), (-3150,
    -4275, 2490), (54,
    2922, 5085)), 0, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0446 : BasePool := (.leaf ⟨((-765, 5730, -990), (5406, 333,
    -2250), (-2142, -1206,
    -5325)), 0, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0447 : BasePool := (.node gPool2p7_pool7_part_0445
    gPool2p7_pool7_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0448 : BasePool := (.leaf ⟨((-765, 5730, 990), (5406, 333,
    2250), (2142, 1206,
    -5325)), 0, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0449 : BasePool := (.leaf ⟨((-3213, 3690, 3234), (-3366,
    1155,
    -4662), (-3570, -4410,
    1485)), 0, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0450 : BasePool := (.node gPool2p7_pool7_part_0448
    gPool2p7_pool7_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0451 : BasePool := (.node gPool2p7_pool7_part_0447
    gPool2p7_pool7_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0452 : BasePool := (.leaf ⟨((1485, -4662, 3234), (-4410,
    1155,
    3690),
    (-3570, -3366, -3213)), 0, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0453 : BasePool := (.leaf ⟨((-1965, 5094, -2142), (-1530,
    1683, 5406),
    (5310, 2370, 765)), 0, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0454 : BasePool := (.node gPool2p7_pool7_part_0452
    gPool2p7_pool7_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0455 : BasePool := (.leaf ⟨((-45, -4734, 3462), (-5310,
    -1437,
    -2034),
    (2490, -3150, -4275)), 0, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0456 : BasePool := (.leaf ⟨((-3315, 3330, 3510), (4590,
    819,
    3558), (1530,
    4758, -3069)), 0, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0457 : BasePool := (.node gPool2p7_pool7_part_0455
    gPool2p7_pool7_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0458 : BasePool := (.node gPool2p7_pool7_part_0454
    gPool2p7_pool7_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0459 : BasePool := (.node gPool2p7_pool7_part_0451
    gPool2p7_pool7_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0460 : BasePool := (.leaf ⟨((-3315, 558, 4806), (-4590,
    -2205, -2910), (1530, -5406, 1683)), 0, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0461 : BasePool := (.leaf ⟨((2975, -3400, -3740), (-3400,
    1865, -4400), (3740, 4400, -1025)), 2, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0462 : BasePool := (.node gPool2p7_pool7_part_0460
    gPool2p7_pool7_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0463 : BasePool := (.leaf ⟨((-3295, 340, -4840), (940,
    -5695, -1040), (-4760, -1360, 3145)), 3, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0464 : BasePool := (.leaf ⟨((3425, 100, 4760), (4700, 865,
    -3400), (-760, 5800, 425)), 3, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0465 : BasePool := (.node gPool2p7_pool7_part_0463
    gPool2p7_pool7_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0466 : BasePool := (.node gPool2p7_pool7_part_0462
    gPool2p7_pool7_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0467 : BasePool := (.leaf ⟨((-1985, 5420, -1040),
    (-2860, -65, 5120), (4720, 2240, 2665)), 3, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0468 : BasePool := (.leaf ⟨((2615, -1160, -5120), (1720,
    -5215, 2060), (-4960, -2420, -1985)), 4, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0469 : BasePool := (.node gPool2p7_pool7_part_0467
    gPool2p7_pool7_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0470 : BasePool := (.leaf ⟨((-5373, -1614, 1710),
    (1950, -675, 5490), (-1314, 5598, 1155)), 0, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0471 : BasePool := (.leaf ⟨((-3069, 3558, 3510), (4758,
    819, 3330), (1530, 4590, -3315)), 0, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0472 : BasePool := (.node gPool2p7_pool7_part_0470
    gPool2p7_pool7_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0473 : BasePool := (.node gPool2p7_pool7_part_0469
    gPool2p7_pool7_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0474 : BasePool := (.node gPool2p7_pool7_part_0466
    gPool2p7_pool7_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0475 : BasePool := (.node gPool2p7_pool7_part_0459
    gPool2p7_pool7_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0476 : BasePool := (.leaf ⟨((-1629, 5610, -522), (-3990,
    -765,
    4230), (3978, 1530, 4029)), 0, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0477 : BasePool := (.leaf ⟨((-1155,
    -5490, 1710), (5598, -675, 1614), (-1314, 1950, 5373)), 0, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0478 : BasePool := (.node gPool2p7_pool7_part_0476
    gPool2p7_pool7_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0479 : BasePool := (.leaf ⟨((-2205,
    -3990, -3690), (-5082, 2925, -126), (1926, 3150, -4557)), 0, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0480 : BasePool := (.leaf ⟨((675, 5490,
    -1950), (18, -1965, -5526), (-5826, 630, -243)), 0, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0481 : BasePool := (.node gPool2p7_pool7_part_0479
    gPool2p7_pool7_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0482 : BasePool := (.node gPool2p7_pool7_part_0478
    gPool2p7_pool7_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0483 : BasePool := (.leaf ⟨((-3315, 3510, 3330), (3978,
    4275,
    -546), (-2754, 1950, -4797)), 0, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0484 : BasePool := (.leaf ⟨((2403, 5310, -654), (5346,
    -2355,
    522), (210, -810, -5805)), 0, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0485 : BasePool := (.node gPool2p7_pool7_part_0483
    gPool2p7_pool7_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0486 : BasePool := (.leaf ⟨((5379, 270, -2322), (-270,
    -5715,
    -1290), (-2322, 1290, -5229)), 0, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0487 : BasePool := (.leaf ⟨((-4077, 2586, -3330), (-1290,
    3645, 4410), (4014, 3798, -1965)), 0, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0488 : BasePool := (.node gPool2p7_pool7_part_0486
    gPool2p7_pool7_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0489 : BasePool := (.node gPool2p7_pool7_part_0485
    gPool2p7_pool7_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0490 : BasePool := (.node gPool2p7_pool7_part_0482
    gPool2p7_pool7_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0491 : BasePool := (.leaf ⟨((5229, -2322, -1290), (-2322,
    -5379, 270), (-1290, 270, -5715)), 0, 4,
    14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0492 : BasePool := (.leaf ⟨((-45, 5178, 2754), (-5610, 765,
    -1530), (-1710, -2646, 4947)), 0, 5, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0493 : BasePool := (.node gPool2p7_pool7_part_0491
    gPool2p7_pool7_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0494 : BasePool := (.leaf ⟨((2835, -3978, 3246), (810,
    -3315,
    -4770), (5070, 2754, -1053)), 0, 5, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0495 : BasePool := (.leaf ⟨((-765, 5082, 2826), (5610,
    1395,
    -990), (-1530, 2574, -5043)), 0, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0496 : BasePool := (.node gPool2p7_pool7_part_0494
    gPool2p7_pool7_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0497 : BasePool := (.node gPool2p7_pool7_part_0493
    gPool2p7_pool7_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0498 : BasePool := (.leaf ⟨((-3315, 810, -4770), (-1530,
    -5661, 102), (-4590, 1302, 3411)), 0, 5,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0499 : BasePool := (.leaf ⟨((1485, -4662, -3234), (-4410,
    1155, -3690), (3570, 3366, -3213)), 0, 6, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0500 : BasePool := (.node gPool2p7_pool7_part_0498
    gPool2p7_pool7_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0501 : BasePool := (.leaf ⟨((5085, -2718, 1074), (-1710,
    -4515, -3330), (2370, 2574, -4707)), 0, 6,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0502 : BasePool := (.leaf ⟨((-3315, -810, -4770), (1530,
    -5661, -102), (-4590, -1302, 3411)), 0, 6, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0503 : BasePool := (.node gPool2p7_pool7_part_0501
    gPool2p7_pool7_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0504 : BasePool := (.node gPool2p7_pool7_part_0500
    gPool2p7_pool7_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0505 : BasePool := (.node gPool2p7_pool7_part_0497
    gPool2p7_pool7_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0506 : BasePool := (.node gPool2p7_pool7_part_0490
    gPool2p7_pool7_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0507 : BasePool := (.node gPool2p7_pool7_part_0475
    gPool2p7_pool7_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0508 : BasePool := (.node gPool2p7_pool7_part_0444
    gPool2p7_pool7_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0509 : BasePool := (.node gPool2p7_pool7_part_0381
    gPool2p7_pool7_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p7_pool7_part_0510 : BasePool := (.node gPool2p7_pool7_part_0254
    gPool2p7_pool7_part_0509)

/-- Generated certificate root. -/
noncomputable def pool7 : BasePool := gPool2p7_pool7_part_0510

theorem pool7_ok : poolValid 17 23 dirs17 dirs23 pool7 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
