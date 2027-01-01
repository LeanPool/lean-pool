/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p10 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool10` for the quad geo pool2p10 case. -/
noncomputable abbrev gPool2p10_pool10_part_0000 : BasePool := (.leaf ⟨((-1921, -5372, 1360), (-4828,
    2329, 2380), (-2720, -340, -5185)), 4, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0001 : BasePool := (.leaf ⟨((765, -3570, 4590), (-4590,
    -3213,
    -1734), (3570, -3366, -3213)), 0, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0002 : BasePool := (.node gPool2p10_pool10_part_0000
    gPool2p10_pool10_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0003 : BasePool := (.leaf ⟨((4995, 990, -2910), (-1290,
    5715,
    -270), (2790, 870, 5085)), 0, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0004 : BasePool := (.leaf ⟨((765, -4230, 3990), (3570,
    -2835, -3690),
    (4590, 2910, 2205)), 0, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0005 : BasePool := (.node gPool2p10_pool10_part_0003
    gPool2p10_pool10_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0006 : BasePool := (.node gPool2p10_pool10_part_0002
    gPool2p10_pool10_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0007 : BasePool := (.leaf ⟨((4505, -2516, -2788), (340,
    -4063,
    4216), (-3740, -3400, -2975)), 3, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0008 : BasePool := (.leaf ⟨((1683, -1530, 5406), (5610,
    765,
    -1530),
    (-306, 5610, 1683)), 0, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0009 : BasePool := (.node gPool2p10_pool10_part_0007
    gPool2p10_pool10_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0010 : BasePool := (.leaf ⟨((799, 4760, -3332), (4760,
    -2465, -2380),
    (-3332, -2380, -4199)), 3, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0011 : BasePool := (.leaf ⟨((425, 5848, -136), (-4760,
    425,
    3400), (3400,
    -136, 4777)), 3, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0012 : BasePool := (.node gPool2p10_pool10_part_0010
    gPool2p10_pool10_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0013 : BasePool := (.node gPool2p10_pool10_part_0009
    gPool2p10_pool10_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0014 : BasePool := (.node gPool2p10_pool10_part_0006
    gPool2p10_pool10_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0015 : BasePool := (.leaf ⟨((2585, -940, 5180), (220,
    5785,
    940), (-5260, -220, 2585)), 1, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0016 : BasePool := (.leaf ⟨((765, 5610, -1530), (-5814,
    765,
    -102),
    (102, 1530, 5661)), 0, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0017 : BasePool := (.node gPool2p10_pool10_part_0015
    gPool2p10_pool10_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0018 : BasePool := (.leaf ⟨((-765, 5610, 1530), (-990,
    1395,
    -5610),
    (-5730, -990, 765)), 0, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0019 : BasePool := (.leaf ⟨((-5805, -210, -810), (-810,
    2835, 5070), (210,
    5130, -2835)), 0, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0020 : BasePool := (.node gPool2p10_pool10_part_0018
    gPool2p10_pool10_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0021 : BasePool := (.node gPool2p10_pool10_part_0017
    gPool2p10_pool10_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0022 : BasePool := (.leaf ⟨((2975, -1496, -4828), (3400,
    -3553,
    3196), (-3740, -4420, -935)), 3, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0023 : BasePool := (.leaf ⟨((-2975, -5032, -476), (-4760,
    2975,
    -1700), (1700, -476, -5593)), 3, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0024 : BasePool := (.node gPool2p10_pool10_part_0022
    gPool2p10_pool10_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0025 : BasePool := (.leaf ⟨((5785, -740, -620), (-620,
    -5735,
    1060), (-740, -980, -5735)), 1, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0026 : BasePool := (.leaf ⟨((1025, -5500, 1760), (5500,
    385,
    -2000),
    (1760, 2000, 5225)), 1, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0027 : BasePool := (.node gPool2p10_pool10_part_0025
    gPool2p10_pool10_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0028 : BasePool := (.node gPool2p10_pool10_part_0024
    gPool2p10_pool10_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0029 : BasePool := (.node gPool2p10_pool10_part_0021
    gPool2p10_pool10_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0030 : BasePool := (.node gPool2p10_pool10_part_0014
    gPool2p10_pool10_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0031 : BasePool := (.leaf ⟨((1965, -1530,
    -5310), (4770, 3315, 810), (2790, -4590, 2355)), 0, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0032 : BasePool := (.leaf ⟨((1965, 4770, 2790),
    (1530, -3315, 4590), (5310, -810, -2355)), 0, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0033 : BasePool := (.node gPool2p10_pool10_part_0031
    gPool2p10_pool10_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0034 : BasePool := (.leaf ⟨((-415, 5560, 1820),
    (-1480, -1865, 5360), (5660, -80, 1535)), 3, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0035 : BasePool := (.leaf ⟨((4375, 3200, 2240), (3200,
    -4865, 700), (2240, 700, -5375)), 4, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0036 : BasePool := (.node gPool2p10_pool10_part_0034
    gPool2p10_pool10_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0037 : BasePool := (.node gPool2p10_pool10_part_0033
    gPool2p10_pool10_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0038 : BasePool := (.leaf ⟨((627, -450, 5814),
    (-4014, -4275, 102), (4230, -3990, -765)), 0, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0039 : BasePool := (.leaf ⟨((5283, 870, -2394), (1194,
    -5715, 558), (-2250, -990, -5325)), 0, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0040 : BasePool := (.node gPool2p10_pool10_part_0038
    gPool2p10_pool10_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0041 : BasePool := (.leaf ⟨((1155, 1926, 5418), (-4410,
    3843, -426), (-3690, -3990, 2205)), 0, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0042 : BasePool := (.leaf ⟨((1485, 3570, -4410), (-5670,
    765,
    -1290), (-210, 4590, 3645)), 0, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0043 : BasePool := (.node gPool2p10_pool10_part_0041
    gPool2p10_pool10_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0044 : BasePool := (.node gPool2p10_pool10_part_0040
    gPool2p10_pool10_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0045 : BasePool := (.node gPool2p10_pool10_part_0037
    gPool2p10_pool10_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0046 : BasePool := (.leaf ⟨((765, 2370,
    -5310), (-1530, -5085, -2490), (-5610, 1710, -45)), 0, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0047 : BasePool := (.leaf ⟨((-289, -5780,
    -952), (-340, -935, 5780), (-5848, 340, -289)), 3, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0048 : BasePool := (.node gPool2p10_pool10_part_0046
    gPool2p10_pool10_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0049 : BasePool := (.leaf ⟨((5855, -40,
    -340), (40, -5705, 1360), (-340, -1360, -5695)), 1, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0050 : BasePool := (.leaf ⟨((-5015, 80, 3040),
    (1360, -5185, 2380), (2720, 2740, 4415)), 3, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0051 : BasePool := (.node gPool2p10_pool10_part_0049
    gPool2p10_pool10_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0052 : BasePool := (.node gPool2p10_pool10_part_0048
    gPool2p10_pool10_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0053 : BasePool := (.leaf ⟨((4125, -990,
    4050), (1458, -4995, -2706), (3906, 2910, -3267)), 0, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0054 : BasePool := (.leaf ⟨((4797, 3330, 546),
    (-2754, 3315, 3978), (1950, -3510, 4275)), 0, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0055 : BasePool := (.node gPool2p10_pool10_part_0053
    gPool2p10_pool10_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0056 : BasePool := (.leaf ⟨((-4125, -990, 4050),
    (-4158, 1395, -3894), (-306, -5610, -1683)), 0, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0057 : BasePool := (.leaf ⟨((-4653, -3570, 54), (654,
    -765, 5778), (-3510, 4590, 1005)), 0, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0058 : BasePool := (.node gPool2p10_pool10_part_0056
    gPool2p10_pool10_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0059 : BasePool := (.node gPool2p10_pool10_part_0055
    gPool2p10_pool10_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0060 : BasePool := (.node gPool2p10_pool10_part_0052
    gPool2p10_pool10_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0061 : BasePool := (.node gPool2p10_pool10_part_0045
    gPool2p10_pool10_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0062 : BasePool := (.node gPool2p10_pool10_part_0030
    gPool2p10_pool10_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0063 : BasePool := (.leaf ⟨((2205, -2910, -4590), (-978,
    -5085, 2754), (-5346, -270, -2397)), 0, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0064 : BasePool := (.leaf ⟨((2019, -5310, 1458), (4590,
    765,
    -3570), (3042, 2370, 4419)), 0, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0065 : BasePool := (.node gPool2p10_pool10_part_0063
    gPool2p10_pool10_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0066 : BasePool := (.leaf ⟨((573, -4914, -3150), (3150,
    2925, -3990), (4914, -1302, 2925)), 0, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0067 : BasePool := (.leaf ⟨((2397, 2754, -4590), (4590,
    -3645, 210), (-2754, -3678, -3645)), 0, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0068 : BasePool := (.node gPool2p10_pool10_part_0066
    gPool2p10_pool10_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0069 : BasePool := (.node gPool2p10_pool10_part_0065
    gPool2p10_pool10_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0070 : BasePool := (.leaf ⟨((3213, 1566, -4650), (4590,
    1005, 3510), (1734, -5562, -675)), 0, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0071 : BasePool := (.leaf ⟨((-5085, -1530, 2490), (-2790,
    4029, -3222), (-870, -3978, -4221)), 0, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0072 : BasePool := (.node gPool2p10_pool10_part_0070
    gPool2p10_pool10_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0073 : BasePool := (.leaf ⟨((-2835, 2394, -4542), (-5130,
    -1533, 2394), (-210, 5130, 2835)), 0, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0074 : BasePool := (.leaf ⟨((-675, 3222, 4854), (-3510,
    -4125, 2250), (4650, -2646, 2403)), 0, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0075 : BasePool := (.node gPool2p10_pool10_part_0073
    gPool2p10_pool10_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0076 : BasePool := (.node gPool2p10_pool10_part_0072
    gPool2p10_pool10_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0077 : BasePool := (.node gPool2p10_pool10_part_0069
    gPool2p10_pool10_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0078 : BasePool := (.leaf ⟨((-4995, 2922, 954), (1290,
    3645,
    -4410), (-2790, -3546, -3747)),
    0, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0079 : BasePool := (.leaf ⟨((2585, 548, -5236), (2980,
    -4961, 952), (-4340, -3080, -2465)), 1, 5, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0080 : BasePool := (.node gPool2p10_pool10_part_0078
    gPool2p10_pool10_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0081 : BasePool := (.leaf ⟨((-1319, 1580, -5492), (3308,
    -4385, -2056), (-4660, -3560, 95)), 3, 2,
    5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0082 : BasePool := (.leaf ⟨((2497, 5120, 1396), (1040,
    -1985, 5420), (5204, -2060, -1753)), 3, 2, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0083 : BasePool := (.node gPool2p10_pool10_part_0081
    gPool2p10_pool10_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0084 : BasePool := (.node gPool2p10_pool10_part_0080
    gPool2p10_pool10_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0085 : BasePool := (.leaf ⟨((-4151, -3400, 2368), (2632,
    425, 5224), (-3200, 4760, 1225)), 3,
    3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0086 : BasePool := (.leaf ⟨((4225, 3740, 1600), (-3644,
    4505, -908), (-1808, -340, 5569)), 3, 3, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0087 : BasePool := (.node gPool2p10_pool10_part_0085
    gPool2p10_pool10_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0088 : BasePool := (.leaf ⟨((1055, -3260, 4760), (-124,
    4825, 3332), (-5768, -700, 799)), 3, 3, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0089 : BasePool := (.leaf ⟨((-2431, 4420, -2992), (-1508,
    2585, 5044), (5120, 2860, 65)), 3, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0090 : BasePool := (.node gPool2p10_pool10_part_0088
    gPool2p10_pool10_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0091 : BasePool := (.node gPool2p10_pool10_part_0087
    gPool2p10_pool10_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0092 : BasePool := (.node gPool2p10_pool10_part_0084
    gPool2p10_pool10_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0093 : BasePool := (.node gPool2p10_pool10_part_0077
    gPool2p10_pool10_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0094 : BasePool := (.leaf ⟨((-4865, 2480, 2140), (3200,
    4417, 2156), (-700, 2956,
    -5017)), 3, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0095 : BasePool := (.leaf ⟨((-1055, 3524, -4568), (3140,
    -3545, -3460), (-4840, -3068,
    -1249)), 3, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0096 : BasePool := (.node gPool2p10_pool10_part_0094
    gPool2p10_pool10_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0097 : BasePool := (.leaf ⟨((2215, 1844, -5108), (-3860,
    4415, -80), (3820, 3392,
    2881)), 3, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0098 : BasePool := (.leaf ⟨((-1895, -4636, 3052), (-3460,
    -1535, -4480), (4340, -3248,
    -2239)), 3, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0099 : BasePool := (.node gPool2p10_pool10_part_0097
    gPool2p10_pool10_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0100 : BasePool := (.node gPool2p10_pool10_part_0096
    gPool2p10_pool10_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0101 : BasePool := (.leaf ⟨((3145, -3736, -3248), (4760,
    1225, 3200),
    (-1360, -4352, 3689)), 3, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0102 : BasePool := (.leaf ⟨((-1111, 3400, 4648), (-5752,
    -425, -1064),
    (-280, -4760, 3415)), 4, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0103 : BasePool := (.node gPool2p10_pool10_part_0101
    gPool2p10_pool10_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0104 : BasePool := (.leaf ⟨((1225, 4760, 3200), (-5224,
    -425, 2632),
    (2368, -3400, 4151)), 4, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0105 : BasePool := (.leaf ⟨((5503, 1820, 896), (700,
    -4135,
    4100), (1904,
    -3740, -4097)), 4, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0106 : BasePool := (.node gPool2p10_pool10_part_0104
    gPool2p10_pool10_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0107 : BasePool := (.node gPool2p10_pool10_part_0103
    gPool2p10_pool10_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0108 : BasePool := (.node gPool2p10_pool10_part_0100
    gPool2p10_pool10_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0109 : BasePool := (.leaf ⟨((551, 5332, 2380), (-2900,
    -1825, 4760), (5068, -1624, 2465)), 4, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0110 : BasePool := (.leaf ⟨((2777, -3836, 3460), (-1636,
    3073,
    4720), (-4900, -3200, 385)), 4, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0111 : BasePool := (.node gPool2p10_pool10_part_0109
    gPool2p10_pool10_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0112 : BasePool := (.leaf ⟨((-3785, 3608, -2656), (4120,
    4169,
    -208), (1760, -2000, -5225)), 4, 5, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0113 : BasePool := (.leaf ⟨((-1025, 3344, -4708), (1760,
    4735, 2980),
    (5500, -892, -1831)), 4, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0114 : BasePool := (.node gPool2p10_pool10_part_0112
    gPool2p10_pool10_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0115 : BasePool := (.node gPool2p10_pool10_part_0111
    gPool2p10_pool10_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0116 : BasePool := (.leaf ⟨((1985, 4960, -2420), (4720,
    -193,
    3476), (2860, -3124, -4057)), 4, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0117 : BasePool := (.leaf ⟨((415, -4792, 3356), (1480,
    -3169,
    -4708), (5660, 1180, 985)), 4, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0118 : BasePool := (.node gPool2p10_pool10_part_0116
    gPool2p10_pool10_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0119 : BasePool := (.leaf ⟨((-1535, 1508, 5456), (-5380,
    1369,
    -1892), (-1760, -5500, 1025)), 4, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0120 : BasePool := (.leaf ⟨((1955, -782, 5474), (3910,
    4301,
    -782),
    (-3910, 3910, 1955)), 3, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0121 : BasePool := (.node gPool2p10_pool10_part_0119
    gPool2p10_pool10_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0122 : BasePool := (.node gPool2p10_pool10_part_0118
    gPool2p10_pool10_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0123 : BasePool := (.node gPool2p10_pool10_part_0115
    gPool2p10_pool10_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0124 : BasePool := (.node gPool2p10_pool10_part_0108
    gPool2p10_pool10_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0125 : BasePool := (.node gPool2p10_pool10_part_0093
    gPool2p10_pool10_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0126 : BasePool := (.node gPool2p10_pool10_part_0062
    gPool2p10_pool10_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0127 : BasePool := (.leaf ⟨((-3519, 0, -4692), (2208,
    -5175,
    -1656), (-4140, -2760, 3105)), 0, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0128 : BasePool := (.leaf ⟨((345,
    4140, -4140), (828, 4071, 4140), (5796, -828, -345)), 0, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0129 : BasePool := (.node gPool2p10_pool10_part_0127
    gPool2p10_pool10_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0130 : BasePool := (.leaf ⟨((-1955,
    -3910, 3910), (-4462, 3565, 1334), (-3266, -2530, -4163)), 3, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0131 : BasePool := (.leaf ⟨((765, 1530,
    5610), (5610, -1683, -306), (1530, 5406, -1683)), 0, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0132 : BasePool := (.node gPool2p10_pool10_part_0130
    gPool2p10_pool10_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0133 : BasePool := (.node gPool2p10_pool10_part_0129
    gPool2p10_pool10_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0134 : BasePool := (.leaf ⟨((2835, -4230, -2910), (-810,
    -3651, 4518), (-5070, -1782, -2349)), 0, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0135 : BasePool := (.leaf ⟨((3315, -3330, 3510), (1530,
    -3315, -4590), (4590, 3510, -1005)), 0, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0136 : BasePool := (.node gPool2p10_pool10_part_0134
    gPool2p10_pool10_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0137 : BasePool := (.leaf ⟨((425, 4760, -3400), (-1768,
    -3145, -4624), (-5576, 1360, 1207)), 1, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0138 : BasePool := (.leaf ⟨((-765, 3762, -4434), (4590,
    -2355, -2790), (-3570, -3834, -2637)), 0, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0139 : BasePool := (.node gPool2p10_pool10_part_0137
    gPool2p10_pool10_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0140 : BasePool := (.node gPool2p10_pool10_part_0136
    gPool2p10_pool10_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0141 : BasePool := (.node gPool2p10_pool10_part_0133
    gPool2p10_pool10_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0142 : BasePool := (.leaf ⟨((-765, 5670, -1290), (1530,
    -1059, -5562), (-5610, -1062, -1341)), 0,
    5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0143 : BasePool := (.leaf ⟨((1025, 1760, -5500), (-5456,
    -1535, -1508), (-1892, 5380, 1369)), 1, 2,
    6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0144 : BasePool := (.node gPool2p10_pool10_part_0142
    gPool2p10_pool10_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0145 : BasePool := (.leaf ⟨((1855, -2560, -4940), (-1904,
    -5185, 1972), (-5228, 980, -2471)), 3,
    3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0146 : BasePool := (.leaf ⟨((-4135, 4132, -476), (1820,
    2401, 5032), (3740, 3400, -2975)), 4, 6, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0147 : BasePool := (.node gPool2p10_pool10_part_0145
    gPool2p10_pool10_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0148 : BasePool := (.node gPool2p10_pool10_part_0144
    gPool2p10_pool10_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0149 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-1886,
    -3427, 4370), (-5198, 2714,
    -115)), 4, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0150 : BasePool := (.leaf ⟨((1025, 1760, -5500), (1760,
    5225, 2000), (5500, -2000, 385)),
    1, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0151 : BasePool := (.node gPool2p10_pool10_part_0149
    gPool2p10_pool10_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0152 : BasePool := (.leaf ⟨((-985, 4540, 3580), (3820,
    -2215, 3860), (4340, 2980, -2585)),
    4, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0153 : BasePool := (.leaf ⟨((-1395, -5610, -990), (990,
    765,
    -5730), (5610, -1530, 765)), 0, 0, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0154 : BasePool := (.node gPool2p10_pool10_part_0152
    gPool2p10_pool10_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0155 : BasePool := (.node gPool2p10_pool10_part_0151
    gPool2p10_pool10_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0156 : BasePool := (.node gPool2p10_pool10_part_0148
    gPool2p10_pool10_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0157 : BasePool := (.node gPool2p10_pool10_part_0141
    gPool2p10_pool10_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0158 : BasePool := (.leaf ⟨((-2585, -4420, -2860),
    (-4940,
    935, 3020),
    (-1820, 3740, -4135)), 4, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0159 : BasePool := (.leaf ⟨((1005, 4590, 3510), (5778,
    -765,
    -654), (-54,
    3570, -4653)), 0, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0160 : BasePool := (.node gPool2p10_pool10_part_0158
    gPool2p10_pool10_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0161 : BasePool := (.leaf ⟨((1683, 5406, -1530), (2370,
    765,
    5310), (5094,
    -2142, -1965)), 0, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0162 : BasePool := (.leaf ⟨((5185, 1088, 2516), (-80,
    5441,
    -2188), (-2740, 1900,
    4825)), 4, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0163 : BasePool := (.node gPool2p10_pool10_part_0161
    gPool2p10_pool10_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0164 : BasePool := (.node gPool2p10_pool10_part_0160
    gPool2p10_pool10_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0165 : BasePool := (.leaf ⟨((1955, 5474, -782), (-3910,
    1955, 3910),
    (3910, -782, 4301)), 2, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0166 : BasePool := (.leaf ⟨((5695, -1360, 340), (1360,
    5015,
    -2720), (340,
    2720, 5185)), 3, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0167 : BasePool := (.node gPool2p10_pool10_part_0165
    gPool2p10_pool10_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0168 : BasePool := (.leaf ⟨((-3059, -4738, -1610),
    (-2438,
    3059, -4370),
    (4370, -1610, -3565)), 3, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0169 : BasePool := (.leaf ⟨((-5185, -2720, -340), (-1904,
    4097, -3740),
    (1972, -3196, -4505)), 3, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0170 : BasePool := (.node gPool2p10_pool10_part_0168
    gPool2p10_pool10_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0171 : BasePool := (.node gPool2p10_pool10_part_0167
    gPool2p10_pool10_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0172 : BasePool := (.node gPool2p10_pool10_part_0164
    gPool2p10_pool10_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0173 : BasePool := (.leaf ⟨((4125, 990, 4050),
    (-2250, 5325, 990), (-3510, -2250, 4125)), 0, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0174 : BasePool := (.leaf ⟨((-4131, 4158, 210), (2142,
    1869, 5130), (3570, 3690, -2835)), 0, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0175 : BasePool := (.node gPool2p10_pool10_part_0173
    gPool2p10_pool10_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0176 : BasePool := (.leaf ⟨((-1485, -5670, 210), (3570,
    -765, 4590), (-4410, 1290, 3645)), 0, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0177 : BasePool := (.leaf ⟨((289, 5848, 340), (-952,
    -289,
    5780), (5780, -340, 935)), 1, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0178 : BasePool := (.node gPool2p10_pool10_part_0176
    gPool2p10_pool10_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0179 : BasePool := (.node gPool2p10_pool10_part_0175
    gPool2p10_pool10_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0180 : BasePool := (.leaf ⟨((1865, -3400, -4400),
    (-3400, 2975, -3740), (4400, 3740, -1025)), 2, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0181 : BasePool := (.leaf ⟨((1705, -2840, -4840), (760,
    -4895, 3140), (-5560, -1540, -1055)), 2, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0182 : BasePool := (.node gPool2p10_pool10_part_0180
    gPool2p10_pool10_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0183 : BasePool := (.leaf ⟨((-4825, 700, 3260),
    (1900, -4135, 3700), (2740, 4100, 3175)), 3, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0184 : BasePool := (.leaf ⟨((1005, -4590, 3510), (-5778,
    -765, 654), (-54, -3570, -4653)), 0, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0185 : BasePool := (.node gPool2p10_pool10_part_0183
    gPool2p10_pool10_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0186 : BasePool := (.node gPool2p10_pool10_part_0182
    gPool2p10_pool10_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0187 : BasePool := (.node gPool2p10_pool10_part_0179
    gPool2p10_pool10_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0188 : BasePool := (.node gPool2p10_pool10_part_0172
    gPool2p10_pool10_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0189 : BasePool := (.node gPool2p10_pool10_part_0157
    gPool2p10_pool10_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0190 : BasePool := (.leaf ⟨((-4077, -3330, 2586), (4014,
    -1965, 3798), (-1290, 4410, 3645)), 0, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0191 : BasePool := (.leaf ⟨((-4947, -1530, -2754), (54,
    5085, -2922), (3150, -2490, -4275)), 0, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0192 : BasePool := (.node gPool2p10_pool10_part_0190
    gPool2p10_pool10_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0193 : BasePool := (.leaf ⟨((-5715, 990, -870), (990,
    669,
    -5742), (-870, -5742, -819)), 0, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0194 : BasePool := (.leaf ⟨((-1535,
    -5360, -1820), (-80, -1865, 5560), (-5660, 1480, 415)), 1, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0195 : BasePool := (.node gPool2p10_pool10_part_0193
    gPool2p10_pool10_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0196 : BasePool := (.node gPool2p10_pool10_part_0192
    gPool2p10_pool10_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0197 : BasePool := (.leaf ⟨((4865, -1360, 2980), (-2480,
    -5015, 1760), (2140, -2720, -4735)), 2, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0198 : BasePool := (.leaf ⟨((3905, 560, -4340), (-560,
    -5705, -1240), (-4340, 1240, -3745)), 2, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0199 : BasePool := (.node gPool2p10_pool10_part_0197
    gPool2p10_pool10_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0200 : BasePool := (.leaf ⟨((-3455, -1360, 4540), (-3440,
    -3145, -3560), (3260, -4760, 1055)), 3, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0201 : BasePool := (.leaf ⟨((-1975, -4760, 2800), (4760,
    -2975, -1700), (2800, 1700, 4865)), 4, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0202 : BasePool := (.node gPool2p10_pool10_part_0200
    gPool2p10_pool10_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0203 : BasePool := (.node gPool2p10_pool10_part_0199
    gPool2p10_pool10_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0204 : BasePool := (.node gPool2p10_pool10_part_0196
    gPool2p10_pool10_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0205 : BasePool := (.leaf ⟨((-2215, 340, -5420), (-5380,
    -935, 2140), (-740, 5780, 665)), 4,
    0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0206 : BasePool := (.leaf ⟨((5185, 2720, -340), (-2240,
    3785, -3880), (-1580, 3560, 4385)), 4, 0, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0207 : BasePool := (.node gPool2p10_pool10_part_0205
    gPool2p10_pool10_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0208 : BasePool := (.leaf ⟨((-5695, 340, 1360), (340,
    5855,
    -40), (-1360, 40, -5705)), 4, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0209 : BasePool := (.leaf ⟨((-2355, 810, -5310), (522,
    5805,
    654), (5346, -210, -2403)), 0, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0210 : BasePool := (.node gPool2p10_pool10_part_0208
    gPool2p10_pool10_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0211 : BasePool := (.node gPool2p10_pool10_part_0207
    gPool2p10_pool10_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0212 : BasePool := (.leaf ⟨((-4125, 3510, 2250), (-3222,
    -675, -4854), (-2646, -4650, 2403)), 0, 3, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0213 : BasePool := (.leaf ⟨((4797, 2754, 1950), (-3330,
    3315, 3510), (546, -3978, 4275)), 0, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0214 : BasePool := (.node gPool2p10_pool10_part_0212
    gPool2p10_pool10_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0215 : BasePool := (.leaf ⟨((1053, -2754, -5070), (4770,
    3315, -810), (3246, -3978, 2835)), 0, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0216 : BasePool := (.leaf ⟨((-2925, -3150, -3990), (126,
    4557, -3690), (5082, -1926, -2205)), 0, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0217 : BasePool := (.node gPool2p10_pool10_part_0215
    gPool2p10_pool10_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0218 : BasePool := (.node gPool2p10_pool10_part_0214
    gPool2p10_pool10_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0219 : BasePool := (.node gPool2p10_pool10_part_0211
    gPool2p10_pool10_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0220 : BasePool := (.node gPool2p10_pool10_part_0204
    gPool2p10_pool10_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0221 : BasePool := (.leaf ⟨((-1827, -5514, 810), (-2490,
    45,
    -5310), (4986, -1998,
    -2355)), 0, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0222 : BasePool := (.leaf ⟨((5085, -2922, -54), (2490,
    4275,
    3150), (-1530, -2754, 4947)),
    0, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0223 : BasePool := (.node gPool2p10_pool10_part_0221
    gPool2p10_pool10_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0224 : BasePool := (.leaf ⟨((5081, -1540, 2492), (2492,
    4895, -2056), (-1540, 2840, 4895)),
    1, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0225 : BasePool := (.leaf ⟨((5081, 2492, -1540), (-1540,
    4895, 2840), (2492, -2056, 4895)), 1, 4, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0226 : BasePool := (.node gPool2p10_pool10_part_0224
    gPool2p10_pool10_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0227 : BasePool := (.node gPool2p10_pool10_part_0223
    gPool2p10_pool10_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0228 : BasePool := (.leaf ⟨((-4135, 4100, -700), (-3740,
    -4097, -1904), (-1820, -896,
    5503)), 1, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0229 : BasePool := (.leaf ⟨((-4415, -3392, -1844), (80,
    -2881, 5108), (-3860, 3820, 2215)),
    1, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0230 : BasePool := (.node gPool2p10_pool10_part_0228
    gPool2p10_pool10_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0231 : BasePool := (.leaf ⟨((-3425, -4760, -100), (-4216,
    2975, 2788), (-2212, 1700,
    -5159)), 2, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0232 : BasePool := (.leaf ⟨((-4841, 3040, -1312), (1312,
    3895, 4184), (3040, 3160,
    -3895)), 2, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0233 : BasePool := (.node gPool2p10_pool10_part_0231
    gPool2p10_pool10_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0234 : BasePool := (.node gPool2p10_pool10_part_0230
    gPool2p10_pool10_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0235 : BasePool := (.node gPool2p10_pool10_part_0227
    gPool2p10_pool10_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0236 : BasePool := (.leaf ⟨((4951, -3080, 632), (2632,
    3415,
    -3976), (1720, 3640, 4265)), 2, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0237 : BasePool := (.leaf ⟨((4543, -2000, -3124), (-3200,
    385, -4900),
    (1876, 5500, -793)), 2, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0238 : BasePool := (.node gPool2p10_pool10_part_0236
    gPool2p10_pool10_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0239 : BasePool := (.leaf ⟨((-1535, -5660, 80), (-3196,
    935,
    4828),
    (-4672, 1220, -3329)), 2, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0240 : BasePool := (.leaf ⟨((-2537, -3440, 4016), (4720,
    535, 3440), (-2384,
    4720, 2537)), 2, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0241 : BasePool := (.node gPool2p10_pool10_part_0239
    gPool2p10_pool10_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0242 : BasePool := (.node gPool2p10_pool10_part_0238
    gPool2p10_pool10_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0243 : BasePool := (.leaf ⟨((3073, -3200, 3836), (4720,
    385,
    -3460),
    (1636, 4900, 2777)), 2, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0244 : BasePool := (.leaf ⟨((-2431, -4720, -2492),
    (-3808,
    -385, 4444),
    (-3740, 3460, -2905)), 2, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0245 : BasePool := (.node gPool2p10_pool10_part_0243
    gPool2p10_pool10_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0246 : BasePool := (.leaf ⟨((4769, 308, 3400), (2420,
    3815,
    -3740),
    (-2408, 4444, 2975)), 2, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0247 : BasePool := (.leaf ⟨((5855, -40, 340), (248, 4511,
    -3740), (-236,
    3748, 4505)), 2, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0248 : BasePool := (.node gPool2p10_pool10_part_0246
    gPool2p10_pool10_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0249 : BasePool := (.node gPool2p10_pool10_part_0245
    gPool2p10_pool10_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0250 : BasePool := (.node gPool2p10_pool10_part_0242
    gPool2p10_pool10_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0251 : BasePool := (.node gPool2p10_pool10_part_0235
    gPool2p10_pool10_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0252 : BasePool := (.node gPool2p10_pool10_part_0220
    gPool2p10_pool10_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0253 : BasePool := (.node gPool2p10_pool10_part_0189
    gPool2p10_pool10_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0254 : BasePool := (.node gPool2p10_pool10_part_0126
    gPool2p10_pool10_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0255 : BasePool := (.leaf ⟨((-2585, 2980, 4340), (-548,
    -4961, 3080), (5236, 952, 2465)), 2, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0256 : BasePool := (.leaf ⟨((-2849,
    -4268, 2840), (4180, -3815, -1540), (2968, 1276, 4895)), 2, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0257 : BasePool := (.node gPool2p10_pool10_part_0255
    gPool2p10_pool10_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0258 : BasePool := (.leaf ⟨((-5719,
    392, 1240), (520, 5815, 560), (-1192, 656, -5705)), 2, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0259 : BasePool := (.leaf ⟨((-1825, -1900,
    -5240), (-5548, 89, 1900), (-536, 5548, -1825)), 2, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0260 : BasePool := (.node gPool2p10_pool10_part_0258
    gPool2p10_pool10_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0261 : BasePool := (.node gPool2p10_pool10_part_0257
    gPool2p10_pool10_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0262 : BasePool := (.leaf ⟨((-2215, -5380, -740), (4132,
    -1151, -4000), (3524, -2032, 4225)), 2, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0263 : BasePool := (.leaf ⟨((3967, 4144, 1220), (-4256,
    4033, 140), (-740, -980, 5735)), 2, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0264 : BasePool := (.node gPool2p10_pool10_part_0262
    gPool2p10_pool10_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0265 : BasePool := (.leaf ⟨((-2023, 4964, 2380), (-3964,
    -3073, 3040), (3820, -560, 4415)), 2, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0266 : BasePool := (.leaf ⟨((3785, -4480, 40), (-4352,
    -3689, -1360), (1064, 848, -5705)), 2, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0267 : BasePool := (.node gPool2p10_pool10_part_0265
    gPool2p10_pool10_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0268 : BasePool := (.node gPool2p10_pool10_part_0264
    gPool2p10_pool10_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0269 : BasePool := (.node gPool2p10_pool10_part_0261
    gPool2p10_pool10_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0270 : BasePool := (.leaf ⟨((2945, -4960, 1060), (-5072,
    -2879, 620), (-4, -1228, -5735)), 2, 4,
    11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0271 : BasePool := (.leaf ⟨((3689, 848, 4480), (1360,
    -5705,
    -40), (4352, 1064, -3785)), 2, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0272 : BasePool := (.node gPool2p10_pool10_part_0270
    gPool2p10_pool10_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0273 : BasePool := (.leaf ⟨((2023, 1700, 5236), (5500,
    -385,
    -2000), (-236, 5600, -1727)), 3, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0274 : BasePool := (.leaf ⟨((5705, -560, -1240), (656,
    5815,
    392), (1192, -520, 5719)), 3, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0275 : BasePool := (.node gPool2p10_pool10_part_0273
    gPool2p10_pool10_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0276 : BasePool := (.node gPool2p10_pool10_part_0272
    gPool2p10_pool10_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0277 : BasePool := (.leaf ⟨((-3913, 3640, -2416), (-1720,
    -4265, -3640), (-4016, -1720, 3913)), 3, 3, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0278 : BasePool := (.leaf ⟨((2273, 4540, 2936), (5380,
    -2215, -740), (536, 2980, -5023)), 3, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0279 : BasePool := (.node gPool2p10_pool10_part_0277
    gPool2p10_pool10_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0280 : BasePool := (.leaf ⟨((-1753, -2060, 5204), (5420,
    -1985, 1040), (1396, 5120, 2497)), 3, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0281 : BasePool := (.leaf ⟨((3481, -4708, 340), (-4540,
    -3455, -1360), (1292, 544, -5695)), 3, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0282 : BasePool := (.node gPool2p10_pool10_part_0280
    gPool2p10_pool10_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0283 : BasePool := (.node gPool2p10_pool10_part_0279
    gPool2p10_pool10_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0284 : BasePool := (.node gPool2p10_pool10_part_0276
    gPool2p10_pool10_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0285 : BasePool := (.node gPool2p10_pool10_part_0269
    gPool2p10_pool10_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0286 : BasePool := (.leaf ⟨((4223, -3164, -2560), (-3836,
    -4327, -980), (-1360, 2380,
    -5185)), 3, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0287 : BasePool := (.leaf ⟨((2615, 3400, -4000), (-4280,
    -1207, -3824), (-3040, 4624,
    1943)), 3, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0288 : BasePool := (.node gPool2p10_pool10_part_0286
    gPool2p10_pool10_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0289 : BasePool := (.leaf ⟨((-5185, -2516, 1088), (-1460,
    4505, 3460), (-2320, 2788,
    -4609)), 3, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0290 : BasePool := (.leaf ⟨((-3785, 1760, 4120), (-2720,
    3383, -3944), (-3560, -4456,
    -1367)), 3, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0291 : BasePool := (.node gPool2p10_pool10_part_0289
    gPool2p10_pool10_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0292 : BasePool := (.node gPool2p10_pool10_part_0288
    gPool2p10_pool10_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0293 : BasePool := (.leaf ⟨((5185, 2720, 340), (-80,
    -577,
    5836), (2740,
    -5164, -473)), 3, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0294 : BasePool := (.leaf ⟨((-3545, 3932, 2524), (3140,
    4351, -2368), (-3460, -80,
    -4735)), 3, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0295 : BasePool := (.node gPool2p10_pool10_part_0293
    gPool2p10_pool10_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0296 : BasePool := (.leaf ⟨((2359, -3880, -3712), (4312,
    3785, -1216), (3200,
    -2240, 4375)), 4, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0297 : BasePool := (.leaf ⟨((4385, 340, 3880), (-1900,
    5287,
    1684), (-3400, -2516,
    4063)), 4, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0298 : BasePool := (.node gPool2p10_pool10_part_0296
    gPool2p10_pool10_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0299 : BasePool := (.node gPool2p10_pool10_part_0295
    gPool2p10_pool10_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0300 : BasePool := (.node gPool2p10_pool10_part_0292
    gPool2p10_pool10_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0301 : BasePool := (.leaf ⟨((-935, -5780, 340), (-4420,
    935,
    3740),
    (-3740, 340, -4505)), 1, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0302 : BasePool := (.leaf ⟨((4301, -3910, 782), (1150,
    115,
    -5750), (3818,
    4370, 851)), 1, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0303 : BasePool := (.node gPool2p10_pool10_part_0301
    gPool2p10_pool10_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0304 : BasePool := (.leaf ⟨((-765, 3570, 4590), (-2142,
    4131, -3570), (-5406,
    -2142, 765)), 0, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0305 : BasePool := (.leaf ⟨((1005, 4590, -3510), (-3510,
    3315, 3330), (4590, 1530,
    3315)), 0, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0306 : BasePool := (.node gPool2p10_pool10_part_0304
    gPool2p10_pool10_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0307 : BasePool := (.node gPool2p10_pool10_part_0303
    gPool2p10_pool10_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0308 : BasePool := (.leaf ⟨((3565, -1334, 4462), (2530,
    -4163, -3266),
    (3910, 3910, -1955)), 1, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0309 : BasePool := (.leaf ⟨((675, 3510, 4650), (-1950,
    -4275, 3510), (5490,
    -1950, 675)), 0, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0310 : BasePool := (.node gPool2p10_pool10_part_0308
    gPool2p10_pool10_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0311 : BasePool := (.leaf ⟨((-765, -5610, 1530), (-5310,
    45,
    -2490), (2370,
    -1710, -5085)), 0, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0312 : BasePool := (.leaf ⟨((-5185, -2380, -1360), (-340,
    -2329, 5372), (-2720,
    4828, 1921)), 1, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0313 : BasePool := (.node gPool2p10_pool10_part_0311
    gPool2p10_pool10_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0314 : BasePool := (.node gPool2p10_pool10_part_0310
    gPool2p10_pool10_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0315 : BasePool := (.node gPool2p10_pool10_part_0307
    gPool2p10_pool10_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0316 : BasePool := (.node gPool2p10_pool10_part_0300
    gPool2p10_pool10_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0317 : BasePool := (.node gPool2p10_pool10_part_0285
    gPool2p10_pool10_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0318 : BasePool := (.leaf ⟨((-3145, 1768,
    -4624), (-4760, 425, 3400), (1360, 5576, 1207)), 3, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0319 : BasePool := (.leaf ⟨((-4735, -2720, -2140),
    (1760, -5015, 2480), (-2980, 1360, 4865)), 3, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0320 : BasePool := (.node gPool2p10_pool10_part_0318
    gPool2p10_pool10_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0321 : BasePool := (.leaf ⟨((4275, 3666, -1638),
    (1950, -3987, -3834), (-3510, 2250, -4125)), 0, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0322 : BasePool := (.leaf ⟨((-2431, -2992, -4420),
    (-3808, -2431, 3740), (-3740, 4420, -935)), 1, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0323 : BasePool := (.node gPool2p10_pool10_part_0321
    gPool2p10_pool10_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0324 : BasePool := (.node gPool2p10_pool10_part_0320
    gPool2p10_pool10_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0325 : BasePool := (.leaf ⟨((1985, 5120,
    2060), (4960, -2615, 1720), (2420, 1160, -5215)), 1, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0326 : BasePool := (.leaf ⟨((-3425, -4700, 760),
    (100, 865, 5800), (-4760, 3400, -425)), 1, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0327 : BasePool := (.node gPool2p10_pool10_part_0325
    gPool2p10_pool10_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0328 : BasePool := (.leaf ⟨((4225, -3740, -1600),
    (740, 2975, -5000), (4000, 3400, 2615)), 2, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0329 : BasePool := (.leaf ⟨((4415, 2720, 2740), (3040,
    -5015, 80), (2380, 1360, -5185)), 2, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0330 : BasePool := (.node gPool2p10_pool10_part_0328
    gPool2p10_pool10_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0331 : BasePool := (.node gPool2p10_pool10_part_0327
    gPool2p10_pool10_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0332 : BasePool := (.node gPool2p10_pool10_part_0324
    gPool2p10_pool10_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0333 : BasePool := (.leaf ⟨((4505, 3140,
    -2060), (-340, 3545, 4660), (3740, -3460, 2905)), 2, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0334 : BasePool := (.leaf ⟨((-4947, -1530,
    -2754), (-2646, -765, 5178), (-1710, 5610, -45)), 0, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0335 : BasePool := (.node gPool2p10_pool10_part_0333
    gPool2p10_pool10_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0336 : BasePool := (.leaf ⟨((3747, -2790,
    -3546), (-954, -4995, 2922), (-4410, -1290, -3645)), 0, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0337 : BasePool := (.leaf ⟨((1053, -2754,
    5070), (4770, 3315, 810), (-3246, 3978, 2835)), 0, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0338 : BasePool := (.node gPool2p10_pool10_part_0336
    gPool2p10_pool10_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0339 : BasePool := (.node gPool2p10_pool10_part_0335
    gPool2p10_pool10_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0340 : BasePool := (.leaf ⟨((-1005,
    4590, 3510), (1566, -3213, 4650), (5562, 1734, -675)), 0, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0341 : BasePool := (.leaf ⟨((-3213, 1734,
    4590), (-4650, 675, -3510), (-1566, -5562, 1005)), 0, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0342 : BasePool := (.node gPool2p10_pool10_part_0340
    gPool2p10_pool10_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0343 : BasePool := (.leaf ⟨((3699, 4218,
    1710), (-4218, 2349, 3330), (1710, -3330, 4515)), 0, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0344 : BasePool := (.leaf ⟨((-4903, -1396,
    -2900), (-2804, 4447, 2600), (1580, 3560, -4385)), 2, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0345 : BasePool := (.node gPool2p10_pool10_part_0343
    gPool2p10_pool10_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0346 : BasePool := (.node gPool2p10_pool10_part_0342
    gPool2p10_pool10_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0347 : BasePool := (.node gPool2p10_pool10_part_0339
    gPool2p10_pool10_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0348 : BasePool := (.node gPool2p10_pool10_part_0332
    gPool2p10_pool10_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0349 : BasePool := (.leaf ⟨((1225, -5728, -296), (5600,
    1129, 1328), (-1240, -560, 5705)), 3, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0350 : BasePool := (.leaf ⟨((1225, -5416, 1888), (1240,
    2135, 5320), (-5600, -712, 1591)), 3, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0351 : BasePool := (.node gPool2p10_pool10_part_0349
    gPool2p10_pool10_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0352 : BasePool := (.leaf ⟨((3553, 3400, 3196), (-1496,
    -2975, 4828), (4420, -3740, -935)), 1, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0353 : BasePool := (.leaf ⟨((-1683, -306, -5610), (5490,
    1155, -1710), (1194, -5742, -45)), 0, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0354 : BasePool := (.node gPool2p10_pool10_part_0352
    gPool2p10_pool10_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0355 : BasePool := (.node gPool2p10_pool10_part_0351
    gPool2p10_pool10_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0356 : BasePool := (.leaf ⟨((4543, -3124, -2000), (1876,
    -793, 5500), (-3200, -4900, 385)), 3, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0357 : BasePool := (.leaf ⟨((765, -4590, 3570), (5310,
    2019,
    1458), (-2370, 3042, 4419)), 0, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0358 : BasePool := (.node gPool2p10_pool10_part_0356
    gPool2p10_pool10_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0359 : BasePool := (.leaf ⟨((-4995, -642, 3006), (-2910,
    2835, -4230), (-990, -5094, -2733)), 0, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0360 : BasePool := (.leaf ⟨((-535, -1712, -5584), (-80,
    5609, -1712), (5840, -80, -535)), 3, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0361 : BasePool := (.node gPool2p10_pool10_part_0359
    gPool2p10_pool10_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0362 : BasePool := (.node gPool2p10_pool10_part_0358
    gPool2p10_pool10_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0363 : BasePool := (.node gPool2p10_pool10_part_0355
    gPool2p10_pool10_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0364 : BasePool := (.leaf ⟨((4301, 782, 3910), (-3082,
    4301,
    2530), (-2530, -3910, 3565)), 2, 4, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0365 : BasePool := (.leaf ⟨((5185, -2720, -340), (2720,
    5015, 1360), (-340, -1360, 5695)), 2, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0366 : BasePool := (.node gPool2p10_pool10_part_0364
    gPool2p10_pool10_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0367 : BasePool := (.leaf ⟨((2023, -1700, 5236), (4964,
    2975, -952), (-2380, 4760, 2465)), 1, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0368 : BasePool := (.leaf ⟨((-5815, 520, 560), (760,
    4385,
    3820), (-80, 3860, -4415)), 3, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0369 : BasePool := (.node gPool2p10_pool10_part_0367
    gPool2p10_pool10_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0370 : BasePool := (.node gPool2p10_pool10_part_0366
    gPool2p10_pool10_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0371 : BasePool := (.leaf ⟨((5085, -1530, -2490), (-54,
    4947, -3150), (2922, 2754, 4275)), 0, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0372 : BasePool := (.leaf ⟨((3987, -3666, -2250), (-1950,
    -4275, 3510), (-3834, -1638, -4125)), 0, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0373 : BasePool := (.node gPool2p10_pool10_part_0371
    gPool2p10_pool10_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0374 : BasePool := (.leaf ⟨((1491, 162, 5670), (162,
    5859,
    -210), (-5670, 210, 1485)), 0, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0375 : BasePool := (.leaf ⟨((2259, 4410, 3138), (-2790,
    -1965, 4770), (4638, -3330, 1341)), 0, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0376 : BasePool := (.node gPool2p10_pool10_part_0374
    gPool2p10_pool10_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0377 : BasePool := (.node gPool2p10_pool10_part_0373
    gPool2p10_pool10_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0378 : BasePool := (.node gPool2p10_pool10_part_0370
    gPool2p10_pool10_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0379 : BasePool := (.node gPool2p10_pool10_part_0363
    gPool2p10_pool10_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0380 : BasePool := (.node gPool2p10_pool10_part_0348
    gPool2p10_pool10_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0381 : BasePool := (.node gPool2p10_pool10_part_0317
    gPool2p10_pool10_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0382 : BasePool := (.leaf ⟨((765, 3990, 4230), (102,
    -4275,
    4014),
    (5814, -450, -627)), 0, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0383 : BasePool := (.leaf ⟨((1485, 4410, 3570), (-4410,
    3219, -2142), (-3570,
    -2142, 4131)), 0, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0384 : BasePool := (.node gPool2p10_pool10_part_0382
    gPool2p10_pool10_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0385 : BasePool := (.leaf ⟨((-4995, 2706, -1458), (2910,
    3267, -3906),
    (-990, -4050, -4125)), 0, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0386 : BasePool := (.leaf ⟨((1535, -5380, -1760), (-1508,
    1369, -5500),
    (5456, 1892, -1025)), 2, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0387 : BasePool := (.node gPool2p10_pool10_part_0385
    gPool2p10_pool10_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0388 : BasePool := (.node gPool2p10_pool10_part_0384
    gPool2p10_pool10_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0389 : BasePool := (.leaf ⟨((3519, -4692, 0), (-4692,
    -3519,
    0), (0, 0, -5865)), 0, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0390 : BasePool := (.leaf ⟨((-765, -4590, -3570), (-1530,
    -3315, 4590), (-5610,
    1530, -765)), 0, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0391 : BasePool := (.node gPool2p10_pool10_part_0389
    gPool2p10_pool10_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0392 : BasePool := (.leaf ⟨((-3315, 4590, 1530), (1530,
    -765, 5610), (4590,
    3570, -765)), 0, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0393 : BasePool := (.leaf ⟨((5635, -1610, 230), (1610,
    5405,
    -1610), (230, 1610,
    5635)), 2, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0394 : BasePool := (.node gPool2p10_pool10_part_0392
    gPool2p10_pool10_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0395 : BasePool := (.node gPool2p10_pool10_part_0391
    gPool2p10_pool10_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0396 : BasePool := (.node gPool2p10_pool10_part_0388
    gPool2p10_pool10_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0397 : BasePool := (.leaf ⟨((115, -2530, -5290), (4370,
    3565,
    -1610), (3910, -3910, 1955)), 4, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0398 : BasePool := (.leaf ⟨((5635, 1610, 230), (-1610,
    5405,
    1610),
    (230, -1610, 5635)), 4, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0399 : BasePool := (.node gPool2p10_pool10_part_0397
    gPool2p10_pool10_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0400 : BasePool := (.leaf ⟨((-425, 4760, 3400), (3400,
    2975,
    -3740),
    (-4760, 1700, -2975)), 3, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0401 : BasePool := (.leaf ⟨((-5185, 1360, -2380), (-1360,
    3145, 4760), (2380,
    4760, -2465)), 3, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0402 : BasePool := (.node gPool2p10_pool10_part_0400
    gPool2p10_pool10_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0403 : BasePool := (.node gPool2p10_pool10_part_0399
    gPool2p10_pool10_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0404 : BasePool := (.leaf ⟨((5185, 2720, -340), (-2720,
    5015, -1360),
    (-340, 1360, 5695)), 4, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0405 : BasePool := (.leaf ⟨((-935, -340, 5780), (3740,
    -4505, 340), (4420,
    3740, 935)), 4, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0406 : BasePool := (.node gPool2p10_pool10_part_0404
    gPool2p10_pool10_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0407 : BasePool := (.leaf ⟨((345, -4140, -4140), (-828,
    4071, -4140), (5796,
    828, -345)), 0, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0408 : BasePool := (.leaf ⟨((3519, -2208, 4140), (0,
    5175,
    2760), (-4692, -1656,
    3105)), 0, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0409 : BasePool := (.node gPool2p10_pool10_part_0407
    gPool2p10_pool10_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0410 : BasePool := (.node gPool2p10_pool10_part_0406
    gPool2p10_pool10_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0411 : BasePool := (.node gPool2p10_pool10_part_0403
    gPool2p10_pool10_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0412 : BasePool := (.node gPool2p10_pool10_part_0396
    gPool2p10_pool10_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0413 : BasePool := (.leaf ⟨((-5175, -2760, 0), (-1656,
    3105, 4692), (-2208, 4140, -3519)), 0, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0414 : BasePool := (.leaf ⟨((3105, -2760, 4140), (1656,
    5175,
    2208), (-4692, 0, 3519)), 0, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0415 : BasePool := (.node gPool2p10_pool10_part_0413
    gPool2p10_pool10_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0416 : BasePool := (.leaf ⟨((3519, -4140, -2208), (4692,
    3105,
    1656), (0, -2760, 5175)), 0, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0417 : BasePool := (.leaf ⟨((-4071, 4140, 828), (828,
    -345,
    5796), (4140,
    4140, -345)), 0, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0418 : BasePool := (.node gPool2p10_pool10_part_0416
    gPool2p10_pool10_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0419 : BasePool := (.node gPool2p10_pool10_part_0415
    gPool2p10_pool10_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0420 : BasePool := (.leaf ⟨((-5661, -1530, -102), (-102,
    765, -5814),
    (1530, -5610, -765)), 0, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0421 : BasePool := (.leaf ⟨((1683, -5406, -1530), (306,
    1683, -5610), (5610,
    1530, 765)), 0, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0422 : BasePool := (.node gPool2p10_pool10_part_0420
    gPool2p10_pool10_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0423 : BasePool := (.leaf ⟨((2397, -4590, -2754), (4590,
    3315, -1530), (2754,
    -1530, 4947)), 0, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0424 : BasePool := (.leaf ⟨((-4947, -1530, 2754), (1530,
    3315, 4590), (-2754, 4590,
    -2397)), 0, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0425 : BasePool := (.node gPool2p10_pool10_part_0423
    gPool2p10_pool10_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0426 : BasePool := (.node gPool2p10_pool10_part_0422
    gPool2p10_pool10_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0427 : BasePool := (.node gPool2p10_pool10_part_0419
    gPool2p10_pool10_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0428 : BasePool := (.leaf ⟨((-5175, -1656, 2208), (2760,
    -3105,
    4140), (0, 4692, 3519)), 0, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0429 : BasePool := (.leaf ⟨((-3105, 4140, -2760), (-276,
    3105, 4968),
    (4968, 2760, -1449)), 0, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0430 : BasePool := (.node gPool2p10_pool10_part_0428
    gPool2p10_pool10_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0431 : BasePool := (.leaf ⟨((-3105, 2760, 4140), (-4968,
    -1449,
    -2760), (-276, -4968, 3105)), 0, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0432 : BasePool := (.leaf ⟨((-4131, 3570, -2142), (-2142,
    765, 5406),
    (3570, 4590, 765)), 0, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0433 : BasePool := (.node gPool2p10_pool10_part_0431
    gPool2p10_pool10_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0434 : BasePool := (.node gPool2p10_pool10_part_0430
    gPool2p10_pool10_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0435 : BasePool := (.leaf ⟨((3565, 3910, -2530), (2530,
    -4301,
    -3082), (-3910, 782, -4301)), 2, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0436 : BasePool := (.leaf ⟨((5635, 1610, -230), (1150,
    -4531, -3542),
    (-1150, 3358, -4669)), 3, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0437 : BasePool := (.node gPool2p10_pool10_part_0435
    gPool2p10_pool10_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0438 : BasePool := (.leaf ⟨((-4531, 3542, 1150), (3358,
    4669, -1150),
    (-1610, -230, -5635)), 2, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0439 : BasePool := (.leaf ⟨((3565, -1610, 4370), (-322,
    5405, 2254), (-4646,
    -1610, 3197)), 2, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0440 : BasePool := (.node gPool2p10_pool10_part_0438
    gPool2p10_pool10_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0441 : BasePool := (.node gPool2p10_pool10_part_0437
    gPool2p10_pool10_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0442 : BasePool := (.node gPool2p10_pool10_part_0434
    gPool2p10_pool10_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0443 : BasePool := (.node gPool2p10_pool10_part_0427
    gPool2p10_pool10_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0444 : BasePool := (.node gPool2p10_pool10_part_0412
    gPool2p10_pool10_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0445 : BasePool := (.leaf ⟨((-1955, 5290,
    1610), (782, 1955, -5474), (-5474, -1610, -1357)), 2, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0446 : BasePool := (.leaf ⟨((2093, 230, -5474),
    (-1426, -5635, -782), (-5290, 1610, -1955)), 2, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0447 : BasePool := (.node gPool2p10_pool10_part_0445
    gPool2p10_pool10_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0448 : BasePool := (.leaf ⟨((4669, 230, -3542),
    (-1150, 5635, -1150), (3358, 1610, 4531)), 3, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0449 : BasePool := (.leaf ⟨((-115, 5290, 2530), (5842,
    -115, 506), (506, 2530, -5267)), 4, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0450 : BasePool := (.node gPool2p10_pool10_part_0448
    gPool2p10_pool10_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0451 : BasePool := (.node gPool2p10_pool10_part_0447
    gPool2p10_pool10_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0452 : BasePool := (.leaf ⟨((-4163, -2530, 3266),
    (1334, 3565, 4462), (-3910, 3910, -1955)), 4, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0453 : BasePool := (.leaf ⟨((4669, -3358, 1150), (-3542,
    -4531, 1150), (230, -1610, -5635)), 3, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0454 : BasePool := (.node gPool2p10_pool10_part_0452
    gPool2p10_pool10_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0455 : BasePool := (.leaf ⟨((4669, 3542, -230), (-3358,
    4531, 1610), (1150, -1150, 5635)), 3, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0456 : BasePool := (.leaf ⟨((4505, -1972, 3196), (-340,
    -5185,
    -2720), (3740, 1904, -4097)), 2, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0457 : BasePool := (.node gPool2p10_pool10_part_0455
    gPool2p10_pool10_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0458 : BasePool := (.node gPool2p10_pool10_part_0454
    gPool2p10_pool10_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0459 : BasePool := (.node gPool2p10_pool10_part_0451
    gPool2p10_pool10_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0460 : BasePool := (.leaf ⟨((-5695, 1292,
    544), (-340, 935, -5780), (-1360, -5644, -833)), 2, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0461 : BasePool := (.leaf ⟨((-5015, -1360, -2720),
    (2992, -3145, -3944), (-544, -4760, 3383)), 3, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0462 : BasePool := (.node gPool2p10_pool10_part_0460
    gPool2p10_pool10_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0463 : BasePool := (.leaf ⟨((-2975, 3740, 3400),
    (2788, 4505, -2516), (-4216, 340, -4063)), 3, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0464 : BasePool := (.leaf ⟨((2465, 952, -5236), (-4760,
    2975, -1700), (2380, 4964, 2023)), 3, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0465 : BasePool := (.node gPool2p10_pool10_part_0463
    gPool2p10_pool10_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0466 : BasePool := (.node gPool2p10_pool10_part_0462
    gPool2p10_pool10_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0467 : BasePool := (.leaf ⟨((3553, -4420, 1496),
    (3196, 935, -4828), (3400, 3740, 2975)), 4, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0468 : BasePool := (.leaf ⟨((2975, -4760, -1700), (952,
    2465, -5236), (4964, 2380, 2023)), 4, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0469 : BasePool := (.node gPool2p10_pool10_part_0467
    gPool2p10_pool10_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0470 : BasePool := (.leaf ⟨((-5695, -884, -1088), (340,
    -5287, 2516), (-1360, 2380, 5185)), 4, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0471 : BasePool := (.leaf ⟨((-1921, 5372, 1360), (4828,
    2329,
    -2380), (-2720, 340, -5185)), 2, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0472 : BasePool := (.node gPool2p10_pool10_part_0470
    gPool2p10_pool10_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0473 : BasePool := (.node gPool2p10_pool10_part_0469
    gPool2p10_pool10_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0474 : BasePool := (.node gPool2p10_pool10_part_0466
    gPool2p10_pool10_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0475 : BasePool := (.node gPool2p10_pool10_part_0459
    gPool2p10_pool10_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0476 : BasePool := (.leaf ⟨((4777,
    136, -3400), (3400, -425, 4760), (-136, -5848, -425)), 2, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0477 : BasePool := (.leaf ⟨((-5085, -2370,
    1710), (-1530, -765, -5610), (2490, -5310, 45)), 0, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0478 : BasePool := (.node gPool2p10_pool10_part_0476
    gPool2p10_pool10_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0479 : BasePool := (.leaf ⟨((-2205, 3990,
    3690), (-4590, 765, -3570), (-2910, -4230, 2835)), 0, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0480 : BasePool := (.leaf ⟨((-765, 5610, 1530),
    (5310, 45, 2490), (2370, 1710, -5085)), 0, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0481 : BasePool := (.node gPool2p10_pool10_part_0479
    gPool2p10_pool10_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0482 : BasePool := (.node gPool2p10_pool10_part_0478
    gPool2p10_pool10_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0483 : BasePool := (.leaf ⟨((4097, 3740,
    -1904), (3196, -4505, -1972), (-2720, 340, -5185)), 2, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0484 : BasePool := (.leaf ⟨((5287, 340, 2516),
    (-884, 5695, 1088), (-2380, -1360, 5185)), 2, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0485 : BasePool := (.node gPool2p10_pool10_part_0483
    gPool2p10_pool10_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0486 : BasePool := (.leaf ⟨((5715, 270, -1290),
    (-870, 5085, -2790), (990, 2910, 4995)), 0, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0487 : BasePool := (.leaf ⟨((-2835, 5130, 210), (5070,
    2835, -810), (-810, -210, -5805)), 0, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0488 : BasePool := (.node gPool2p10_pool10_part_0486
    gPool2p10_pool10_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0489 : BasePool := (.node gPool2p10_pool10_part_0485
    gPool2p10_pool10_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0490 : BasePool := (.node gPool2p10_pool10_part_0482
    gPool2p10_pool10_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0491 : BasePool := (.leaf ⟨((5715,
    -1290, -270), (990, 4995, -2910), (870, 2790, 5085)), 0, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0492 : BasePool := (.leaf ⟨((4125, 990,
    -4050), (-2250, 5325, -990), (3510, 2250, 4125)), 0, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0493 : BasePool := (.node gPool2p10_pool10_part_0491
    gPool2p10_pool10_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0494 : BasePool := (.leaf ⟨((5715, 270,
    1290), (-870, 5085, 2790), (-990, -2910, 4995)), 0, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0495 : BasePool := (.leaf ⟨((5085, -2790, 870),
    (2910, 4995, -990), (-270, 1290, 5715)), 0, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0496 : BasePool := (.node gPool2p10_pool10_part_0494
    gPool2p10_pool10_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0497 : BasePool := (.node gPool2p10_pool10_part_0493
    gPool2p10_pool10_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0498 : BasePool := (.leaf ⟨((2835, 2910,
    -4230), (-3690, -2205, -3990), (-3570, 4590, 765)), 0, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0499 : BasePool := (.leaf ⟨((1965, -630, -5490),
    (3330, -4515, 1710), (-4410, -3690, -1155)), 0, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0500 : BasePool := (.node gPool2p10_pool10_part_0498
    gPool2p10_pool10_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0501 : BasePool := (.leaf ⟨((-2355, -810,
    5310), (4590, -3315, 1530), (2790, 4770, 1965)), 0, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0502 : BasePool := (.leaf ⟨((2835, 810, -5070),
    (210, -5805, -810), (-5130, 210, -2835)), 0, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0503 : BasePool := (.node gPool2p10_pool10_part_0501
    gPool2p10_pool10_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0504 : BasePool := (.node gPool2p10_pool10_part_0500
    gPool2p10_pool10_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0505 : BasePool := (.node gPool2p10_pool10_part_0497
    gPool2p10_pool10_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0506 : BasePool := (.node gPool2p10_pool10_part_0490
    gPool2p10_pool10_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0507 : BasePool := (.node gPool2p10_pool10_part_0475
    gPool2p10_pool10_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0508 : BasePool := (.node gPool2p10_pool10_part_0444
    gPool2p10_pool10_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0509 : BasePool := (.node gPool2p10_pool10_part_0381
    gPool2p10_pool10_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p10_pool10_part_0510 : BasePool := (.node gPool2p10_pool10_part_0254
    gPool2p10_pool10_part_0509)

/-- Generated certificate root. -/
noncomputable def pool10 : BasePool := gPool2p10_pool10_part_0510

theorem pool10_ok : poolValid 17 23 dirs17 dirs23 pool10 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
