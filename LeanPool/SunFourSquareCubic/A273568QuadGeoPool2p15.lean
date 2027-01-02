/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p15 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool15` for the quad geo pool2p15 case. -/
noncomputable abbrev gPool2p15_pool15Part0000 : BasePool := (.leaf ⟨((65, 5420, -2240), (2860,
    -1985, -4720), (-5120, -1040, -2665)), 2, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0001 : BasePool := (.leaf ⟨((-935, -5780, -340), (5660,
    -985, 1180), (-1220, -140, 5735)), 2, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0002 : BasePool := (.node gPool2p15_pool15Part0000
    gPool2p15_pool15Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0003 : BasePool := (.leaf ⟨((5185, 2320, 1460), (-1360,
    -535, 5680), (2380, -5360, 65)), 2, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0004 : BasePool := (.leaf ⟨((-5665, 340, -1480), (-980,
    -5185,
    2560), (-1160, 2720, 5065)), 3, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0005 : BasePool := (.node gPool2p15_pool15Part0003
    gPool2p15_pool15Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0006 : BasePool := (.node gPool2p15_pool15Part0002
    gPool2p15_pool15Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0007 : BasePool := (.leaf ⟨((-3415, 280, -4760),
    (-3640, -3935, 2380), (-3080, 4340, 2465)), 4, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0008 : BasePool := (.leaf ⟨((4865, -2480, 2140),
    (-1360, -5015, -2720), (2980, 1760, -4735)), 4, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0009 : BasePool := (.node gPool2p15_pool15Part0007
    gPool2p15_pool15Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0010 : BasePool := (.leaf ⟨((1005, -3510,
    -4590), (54, -4653, 3570), (-5778, -654, -765)), 0, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0011 : BasePool := (.leaf ⟨((4221, 3978, -870),
    (3222, -4029, -2790), (-2490, 1530, -5085)), 0, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0012 : BasePool := (.node gPool2p15_pool15Part0010
    gPool2p15_pool15Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0013 : BasePool := (.node gPool2p15_pool15Part0009
    gPool2p15_pool15Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0014 : BasePool := (.node gPool2p15_pool15Part0006
    gPool2p15_pool15Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0015 : BasePool := (.leaf ⟨((-5805, 810, 210), (-774,
    -5757,
    810), (318, 774, 5805)), 0, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0016 : BasePool := (.leaf ⟨((-2349,
    4218, -3330), (-4218, -3699, -1710), (-3330, 1710, 4515)), 0, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0017 : BasePool := (.node gPool2p15_pool15Part0015
    gPool2p15_pool15Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0018 : BasePool := (.leaf ⟨((3699, -4218, 1710), (4218,
    2349, -3330), (1710, 3330, 4515)), 0, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0019 : BasePool := (.leaf ⟨((2403,
    4854, 2250), (4650, -675, -3510), (-2646, 3222, -4125)), 0, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0020 : BasePool := (.node gPool2p15_pool15Part0018
    gPool2p15_pool15Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0021 : BasePool := (.node gPool2p15_pool15Part0017
    gPool2p15_pool15Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0022 : BasePool := (.leaf ⟨((3651, -4482, -990), (18,
    -1251,
    5730), (-4590, -3570, -765)), 0, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0023 : BasePool := (.leaf ⟨((4029, 1530, -3978), (4230,
    -765, 3990), (522, -5610, -1629)), 0, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0024 : BasePool := (.node gPool2p15_pool15Part0022
    gPool2p15_pool15Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0025 : BasePool := (.leaf ⟨((-2019, -4590, -3042), (5310,
    -765, -2370), (1458, -3570, 4419)), 0, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0026 : BasePool := (.leaf ⟨((-3645, -4590, -210), (4302,
    -3315, -2214), (1614, -1530, 5427)), 0, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0027 : BasePool := (.node gPool2p15_pool15Part0025
    gPool2p15_pool15Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0028 : BasePool := (.node gPool2p15_pool15Part0024
    gPool2p15_pool15Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0029 : BasePool := (.node gPool2p15_pool15Part0021
    gPool2p15_pool15Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0030 : BasePool := (.node gPool2p15_pool15Part0014
    gPool2p15_pool15Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0031 : BasePool := (.leaf ⟨((5427, 1530, -1614), (2214,
    -3315, 4302), (210, -4590, -3645)),
    0, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0032 : BasePool := (.leaf ⟨((-2355, -4590, -2790),
    (-3762,
    -765, 4434), (-3834, 3570, -2637)), 0,
    2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0033 : BasePool := (.node gPool2p15_pool15Part0031
    gPool2p15_pool15Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0034 : BasePool := (.leaf ⟨((4221, 870, 3978), (2490,
    -5085,
    -1530), (3222, 2790, -4029)), 0,
    2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0035 : BasePool := (.leaf ⟨((-3213, 3570, 3366), (-4866,
    -2835, -1638), (630, -3690, 4515)), 0, 2, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0036 : BasePool := (.node gPool2p15_pool15Part0034
    gPool2p15_pool15Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0037 : BasePool := (.node gPool2p15_pool15Part0033
    gPool2p15_pool15Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0038 : BasePool := (.leaf ⟨((2355, -4590, 2790), (-4734,
    -3213, -1290), (2538, -1734,
    -4995)), 0, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0039 : BasePool := (.leaf ⟨((4419, 1458, -3570), (-3042,
    -2019, -4590), (-2370, 5310,
    -765)), 0, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0040 : BasePool := (.node gPool2p15_pool15Part0038
    gPool2p15_pool15Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0041 : BasePool := (.leaf ⟨((3411, 1302, 4590), (102,
    -5661,
    1530), (4770, -810,
    -3315)), 0, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0042 : BasePool := (.leaf ⟨((-5085, -2370, -1710), (1074,
    -4707, 3330), (-2718, 2574,
    4515)), 0, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0043 : BasePool := (.node gPool2p15_pool15Part0041
    gPool2p15_pool15Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0044 : BasePool := (.node gPool2p15_pool15Part0040
    gPool2p15_pool15Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0045 : BasePool := (.node gPool2p15_pool15Part0037
    gPool2p15_pool15Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0046 : BasePool := (.leaf ⟨((-4221, -3222, -2490), (3978,
    -4029,
    -1530), (-870, -2790, 5085)), 0, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0047 : BasePool := (.leaf ⟨((2637, -2166, -4770), (-870,
    5085,
    -2790), (5166, 1962, 1965)), 0, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0048 : BasePool := (.node gPool2p15_pool15Part0046
    gPool2p15_pool15Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0049 : BasePool := (.leaf ⟨((3843, 1926, -3990), (4410,
    -1155,
    3690), (426, -5418, -2205)), 0, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0050 : BasePool := (.leaf ⟨((-1827, 4986, -2490), (810,
    -2355, -5310),
    (-5514, -1998, 45)), 0, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0051 : BasePool := (.node gPool2p15_pool15Part0049
    gPool2p15_pool15Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0052 : BasePool := (.node gPool2p15_pool15Part0048
    gPool2p15_pool15Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0053 : BasePool := (.leaf ⟨((4515, 3330, 1710), (2574,
    -4707,
    2370), (2718, -1074, -5085)), 0, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0054 : BasePool := (.leaf ⟨((-1533, 2394, -5130), (5130,
    2835, -210),
    (2394, -4542, -2835)), 0, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0055 : BasePool := (.node gPool2p15_pool15Part0053
    gPool2p15_pool15Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0056 : BasePool := (.leaf ⟨((-4125, 2250, -3510), (-2646,
    2403,
    4650), (3222, 4854, -675)), 0, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0057 : BasePool := (.leaf ⟨((3645, -4410, -1290), (-3546,
    -3747,
    2790), (-2922, -954, -4995)), 0, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0058 : BasePool := (.node gPool2p15_pool15Part0056
    gPool2p15_pool15Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0059 : BasePool := (.node gPool2p15_pool15Part0055
    gPool2p15_pool15Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0060 : BasePool := (.node gPool2p15_pool15Part0052
    gPool2p15_pool15Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0061 : BasePool := (.node gPool2p15_pool15Part0045
    gPool2p15_pool15Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0062 : BasePool := (.node gPool2p15_pool15Part0030
    gPool2p15_pool15Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0063 : BasePool := (.leaf ⟨((5085, 270, -2910), (-2754,
    2397, -4590), (978, 5346, 2205)), 0, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0064 : BasePool := (.leaf ⟨((243,
    5826, 630), (1950, -675, 5490), (5526, -18, -1965)), 0, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0065 : BasePool := (.node gPool2p15_pool15Part0063
    gPool2p15_pool15Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0066 : BasePool := (.leaf ⟨((-3213,
    -3366, -3570), (-630, 4515, -3690), (4866, -1638, -2835)), 0, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0067 : BasePool := (.leaf ⟨((-723,
    1314, -5670), (-270, -5715, -1290), (-5814, 102, 765)), 0, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0068 : BasePool := (.node gPool2p15_pool15Part0066
    gPool2p15_pool15Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0069 : BasePool := (.node gPool2p15_pool15Part0065
    gPool2p15_pool15Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0070 : BasePool := (.leaf ⟨((2835, 5070, 810), (2910,
    -2349,
    4518), (4230, -1782, -3651)), 0, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0071 : BasePool := (.leaf ⟨((-45,
    1194, -5742), (-5610, -1683, -306), (-1710, 5490, 1155)), 0, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0072 : BasePool := (.node gPool2p15_pool15Part0070
    gPool2p15_pool15Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0073 : BasePool := (.leaf ⟨((1485, -3234, 4662), (-3570,
    3213, 3366), (-4410, -3690, -1155)), 0, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0074 : BasePool := (.leaf ⟨((2355, 2538, -4734), (-2790,
    4995, 1290), (4590, 1734, 3213)), 0, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0075 : BasePool := (.node gPool2p15_pool15Part0073
    gPool2p15_pool15Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0076 : BasePool := (.node gPool2p15_pool15Part0072
    gPool2p15_pool15Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0077 : BasePool := (.node gPool2p15_pool15Part0069
    gPool2p15_pool15Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0078 : BasePool := (.leaf ⟨((-4125, 3834, 1638), (2250,
    3987, -3666), (-3510, -1950, -4275)), 0, 6,
    9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0079 : BasePool := (.leaf ⟨((-1485, -5502, 1386), (210,
    -1485, -5670), (5670, -1386, 573)), 0, 6, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0080 : BasePool := (.node gPool2p15_pool15Part0078
    gPool2p15_pool15Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0081 : BasePool := (.leaf ⟨((4063, -2516, 3400), (-1684,
    -5287, -1900), (3880, 340, -4385)), 1, 1, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0082 : BasePool := (.leaf ⟨((4225, 1600, -3740), (2992,
    2431, 4420), (2756, -5092, 935)), 1, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0083 : BasePool := (.node gPool2p15_pool15Part0081
    gPool2p15_pool15Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0084 : BasePool := (.node gPool2p15_pool15Part0080
    gPool2p15_pool15Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0085 : BasePool := (.leaf ⟨((-4993, -2524, 1760), (-3076,
    4007, -2980), (80, -3460, -4735)), 1, 1,
    5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0086 : BasePool := (.leaf ⟨((-2431, -3808, 3740), (-560,
    -3905, -4340), (5308, -2156, 1255)), 1, 1, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0087 : BasePool := (.node gPool2p15_pool15Part0085
    gPool2p15_pool15Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0088 : BasePool := (.leaf ⟨((3175, 3700, -3260), (268,
    -4001, -4280), (-4924, 2168, -2335)), 1, 1,
    10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0089 : BasePool := (.leaf ⟨((-2615, -320, -5240), (5248,
    -311, -2600), (-136, -5848, 425)), 1, 1, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0090 : BasePool := (.node gPool2p15_pool15Part0088
    gPool2p15_pool15Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0091 : BasePool := (.node gPool2p15_pool15Part0087
    gPool2p15_pool15Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0092 : BasePool := (.node gPool2p15_pool15Part0084
    gPool2p15_pool15Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0093 : BasePool := (.node gPool2p15_pool15Part0077
    gPool2p15_pool15Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0094 : BasePool := (.leaf ⟨((-5225, -2000, -1760),
    (-2608,
    4631, 2480), (544,
    2992, -5015)), 1, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0095 : BasePool := (.leaf ⟨((-4199, -3332, 2380), (4060,
    -2945, 3040), (-532, 3824,
    4415)), 1, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0096 : BasePool := (.node gPool2p15_pool15Part0094
    gPool2p15_pool15Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0097 : BasePool := (.leaf ⟨((5287, -1484, -2060), (-884,
    -5537, 1720), (-2380,
    -1240, -5215)), 1, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0098 : BasePool := (.leaf ⟨((4121, -2380, 3428), (-4172,
    -2465, 3304), (100,
    -4760, -3425)), 1, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0099 : BasePool := (.node gPool2p15_pool15Part0097
    gPool2p15_pool15Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0100 : BasePool := (.node gPool2p15_pool15Part0096
    gPool2p15_pool15Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0101 : BasePool := (.leaf ⟨((4225, -3740, 1600), (-2756,
    -935,
    5092), (-2992, -4420, -2431)), 1, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0102 : BasePool := (.leaf ⟨((-5185, -340, 2720), (-2636,
    2215,
    -4748), (-752, -5420, -2111)), 1, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0103 : BasePool := (.node gPool2p15_pool15Part0101
    gPool2p15_pool15Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0104 : BasePool := (.leaf ⟨((4543, -2000, 3124), (-3200,
    385, 4900), (-1876, -5500, -793)), 1, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0105 : BasePool := (.leaf ⟨((-2791, 1220, 5012), (2212,
    -4865,
    2416), (4660, 3040, 1855)), 1, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0106 : BasePool := (.node gPool2p15_pool15Part0104
    gPool2p15_pool15Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0107 : BasePool := (.node gPool2p15_pool15Part0103
    gPool2p15_pool15Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0108 : BasePool := (.node gPool2p15_pool15Part0100
    gPool2p15_pool15Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0109 : BasePool := (.leaf ⟨((-4097, -4100,
    -896), (3740, -4135, 1820), (-1904, 700, 5503)), 1, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0110 : BasePool := (.leaf ⟨((-2905, 1148, 4964),
    (3460, 4639, 952), (-3740, 3400, -2975)), 1, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0111 : BasePool := (.node gPool2p15_pool15Part0109
    gPool2p15_pool15Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0112 : BasePool := (.leaf ⟨((4865, 848, 3164),
    (320, -5761, 1052), (3260, -700, -4825)), 1, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0113 : BasePool := (.leaf ⟨((5815, -80, 760), (80, -5737,
    -1216), (760, 1216, -5687)), 1, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0114 : BasePool := (.node gPool2p15_pool15Part0112
    gPool2p15_pool15Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0115 : BasePool := (.node gPool2p15_pool15Part0111
    gPool2p15_pool15Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0116 : BasePool := (.leaf ⟨((-5215, 2420, 1160), (-140,
    -2777, 5164), (2680, 4564, 2527)), 1, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0117 : BasePool := (.leaf ⟨((4895, -1276, -2968), (-1540,
    3815,
    -4180), (2840, 4268, 2849)), 1, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0118 : BasePool := (.node gPool2p15_pool15Part0116
    gPool2p15_pool15Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0119 : BasePool := (.leaf ⟨((-2585, 3580, -3860), (-220,
    4223, 4064), (5260, 1936, -1727)), 1, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0120 : BasePool := (.leaf ⟨((5215, -2228, -1496), (-2380,
    -2329,
    -4828), (1240, 4900, -2975)), 1, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0121 : BasePool := (.node gPool2p15_pool15Part0119
    gPool2p15_pool15Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0122 : BasePool := (.node gPool2p15_pool15Part0118
    gPool2p15_pool15Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0123 : BasePool := (.node gPool2p15_pool15Part0115
    gPool2p15_pool15Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0124 : BasePool := (.node gPool2p15_pool15Part0108
    gPool2p15_pool15Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0125 : BasePool := (.node gPool2p15_pool15Part0093
    gPool2p15_pool15Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0126 : BasePool := (.node gPool2p15_pool15Part0062
    gPool2p15_pool15Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0127 : BasePool := (.leaf ⟨((-5065, 1160, 2720), (-1160,
    4183, -3944), (-2720, -3944, -3383)), 1, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0128 : BasePool := (.leaf ⟨((-5735, 1132, -476), (980,
    2849,
    -5032), (-740, -5000, -2975)), 1, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0129 : BasePool := (.node gPool2p15_pool15Part0127
    gPool2p15_pool15Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0130 : BasePool := (.leaf ⟨((4505, 2516, -2788), (2060,
    1985, 5120), (3140, -4912, 641)), 1, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0131 : BasePool := (.leaf ⟨((-4865, 3268, -224), (2980,
    4249, -2732), (-1360, -2380, -5185)), 1, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0132 : BasePool := (.node gPool2p15_pool15Part0130
    gPool2p15_pool15Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0133 : BasePool := (.node gPool2p15_pool15Part0129
    gPool2p15_pool15Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0134 : BasePool := (.leaf ⟨((3895, 4384, 88), (3040,
    -2615,
    -4280), (-3160, 2888, -4009)), 1, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0135 : BasePool := (.leaf ⟨((-3145, 3944, -2992), (4840,
    1705, -2840), (-1040, -3992, -4169)), 1, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0136 : BasePool := (.node gPool2p15_pool15Part0134
    gPool2p15_pool15Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0137 : BasePool := (.leaf ⟨((3455, -1636, 4448), (-3260,
    3175, 3700), (-3440, -4652, 961)), 1, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0138 : BasePool := (.leaf ⟨((2111, 4748, -2720), (5420,
    -2215, 340), (-752, -2636, -5185)), 2, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0139 : BasePool := (.node gPool2p15_pool15Part0137
    gPool2p15_pool15Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0140 : BasePool := (.node gPool2p15_pool15Part0136
    gPool2p15_pool15Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0141 : BasePool := (.node gPool2p15_pool15Part0133
    gPool2p15_pool15Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0142 : BasePool := (.leaf ⟨((-5273, 2380, -964), (140,
    2465,
    5320), (2564, 4760, -2273)), 2,
    2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0143 : BasePool := (.leaf ⟨((-2585, -4940, 1820), (-364,
    -1855, -5552), (5252, -2560, 511)), 2, 2, 10,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0144 : BasePool := (.node gPool2p15_pool15Part0142
    gPool2p15_pool15Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0145 : BasePool := (.leaf ⟨((-703, 2420, 5296), (-5780,
    -935, -340), (704, -5260, 2497)), 2, 2, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0146 : BasePool := (.leaf ⟨((-3785, -3560, 2720), (-4120,
    1367, -3944), (1760, -4456, -3383)), 2, 5, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0147 : BasePool := (.node gPool2p15_pool15Part0145
    gPool2p15_pool15Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0148 : BasePool := (.node gPool2p15_pool15Part0144
    gPool2p15_pool15Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0149 : BasePool := (.leaf ⟨((-5185, -2380, 1360), (-1580,
    217, -5644), (2240, -5356, -833)),
    2, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0150 : BasePool := (.leaf ⟨((3295, -3668, 3176), (940,
    4249,
    3932), (-4760, -1700, 2975)), 2, 5, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0151 : BasePool := (.node gPool2p15_pool15Part0149
    gPool2p15_pool15Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0152 : BasePool := (.leaf ⟨((3935, -280, -4340), (280,
    5857,
    -124), (4340, -124, 3943)), 2, 5, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0153 : BasePool := (.leaf ⟨((-2905, -5068, -524), (4660,
    -2399, -2632), (2060, -1720, 5215)), 2, 5, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0154 : BasePool := (.node gPool2p15_pool15Part0152
    gPool2p15_pool15Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0155 : BasePool := (.node gPool2p15_pool15Part0151
    gPool2p15_pool15Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0156 : BasePool := (.node gPool2p15_pool15Part0148
    gPool2p15_pool15Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0157 : BasePool := (.node gPool2p15_pool15Part0141
    gPool2p15_pool15Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0158 : BasePool := (.leaf ⟨((3175, -1004, -4828), (-2740,
    4415, -2720),
    (4100, 3728, 1921)), 2, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0159 : BasePool := (.leaf ⟨((4735, 2980, 1760), (-3460,
    4007, 2524), (80,
    -3076, 4993)), 2, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0160 : BasePool := (.node gPool2p15_pool15Part0158
    gPool2p15_pool15Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0161 : BasePool := (.leaf ⟨((-5185, -1972, -1904), (-980,
    -2471, 5228),
    (-2560, 4940, 1855)), 2, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0162 : BasePool := (.leaf ⟨((4735, 892, 3344), (2980,
    1831,
    -4708), (-1760,
    5500, 1025)), 2, 6, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0163 : BasePool := (.node gPool2p15_pool15Part0161
    gPool2p15_pool15Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0164 : BasePool := (.node gPool2p15_pool15Part0160
    gPool2p15_pool15Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0165 : BasePool := (.leaf ⟨((1727, 5236, 2000), (236,
    2023,
    -5500),
    (-5600, 1700, 385)), 3, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0166 : BasePool := (.leaf ⟨((5735, 1180, -340), (892,
    -5119,
    -2720), (-844,
    2608, -5185)), 3, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0167 : BasePool := (.node gPool2p15_pool15Part0165
    gPool2p15_pool15Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0168 : BasePool := (.leaf ⟨((-4711, 3052, 1700), (2900,
    1825, 4760), (1948,
    4664, -2975)), 3, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0169 : BasePool := (.leaf ⟨((-4249, -2732, -2980),
    (-2380,
    5185, -1360), (3268, 224,
    -4865)), 3, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0170 : BasePool := (.node gPool2p15_pool15Part0168
    gPool2p15_pool15Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0171 : BasePool := (.node gPool2p15_pool15Part0167
    gPool2p15_pool15Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0172 : BasePool := (.node gPool2p15_pool15Part0164
    gPool2p15_pool15Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0173 : BasePool := (.leaf ⟨((-665, -5620, 1540), (908,
    -1631,
    -5560), (5756, -392, 1055)), 3, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0174 : BasePool := (.leaf ⟨((-4327, -3836, 980), (-3164,
    4223, 2560),
    (-2380, 1360, -5185)), 3, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0175 : BasePool := (.node gPool2p15_pool15Part0173
    gPool2p15_pool15Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0176 : BasePool := (.leaf ⟨((5081, -2492, -1540), (1540,
    4895,
    -2840), (2492, 2056, 4895)), 3, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0177 : BasePool := (.leaf ⟨((-3937, -4316, -520), (3484,
    -2713,
    -3860), (2600, -2900, 4385)), 3, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0178 : BasePool := (.node gPool2p15_pool15Part0176
    gPool2p15_pool15Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0179 : BasePool := (.node gPool2p15_pool15Part0175
    gPool2p15_pool15Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0180 : BasePool := (.leaf ⟨((-2945, -1060, 4960),
    (4868, -2201, 2420), (1424, 5332, 1985)), 3, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0181 : BasePool := (.leaf ⟨((4825, -700, -3260), (-1052,
    -5761, -320), (-3164, 848, -4865)), 3, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0182 : BasePool := (.node gPool2p15_pool15Part0180
    gPool2p15_pool15Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0183 : BasePool := (.leaf ⟨((-2905, 4660, 2060), (5068,
    2399, 1720), (524, 2632, -5215)), 3, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0184 : BasePool := (.leaf ⟨((4505, 340, 3740), (908,
    5569,
    -1600), (-3644, 1808, 4225)), 3, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0185 : BasePool := (.node gPool2p15_pool15Part0183
    gPool2p15_pool15Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0186 : BasePool := (.node gPool2p15_pool15Part0182
    gPool2p15_pool15Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0187 : BasePool := (.node gPool2p15_pool15Part0179
    gPool2p15_pool15Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0188 : BasePool := (.node gPool2p15_pool15Part0172
    gPool2p15_pool15Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0189 : BasePool := (.node gPool2p15_pool15Part0157
    gPool2p15_pool15Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0190 : BasePool := (.leaf ⟨((3241, 4760, -1112), (-4888,
    3145, -784), (-40, 1360, 5705)), 3, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0191 : BasePool := (.leaf ⟨((-5119,
    -2720, -892), (-2608, 5185, -844), (1180, -340, -5735)), 3, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0192 : BasePool := (.node gPool2p15_pool15Part0190
    gPool2p15_pool15Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0193 : BasePool := (.leaf ⟨((5159,
    100, -2788), (2212, 3425, 4216), (1700, -4760, 2975)), 3, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0194 : BasePool := (.leaf ⟨((-3041, -520,
    -4988), (3512, -4385, -1684), (-3580, -3860, 2585)), 3, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0195 : BasePool := (.node gPool2p15_pool15Part0193
    gPool2p15_pool15Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0196 : BasePool := (.node gPool2p15_pool15Part0192
    gPool2p15_pool15Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0197 : BasePool := (.leaf ⟨((2849, 4180, -2968), (-4268,
    3815, 1276), (2840, 1540, 4895)), 3, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0198 : BasePool := (.leaf ⟨((-5287, 2380, 884), (2060,
    5215,
    -1720), (-1484, -1240, -5537)), 3, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0199 : BasePool := (.node gPool2p15_pool15Part0197
    gPool2p15_pool15Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0200 : BasePool := (.leaf ⟨((2359, 3200, 4312), (-3712,
    4375, -1216), (-3880, -2240, 3785)), 3, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0201 : BasePool := (.leaf ⟨((4441, 3260, -2012), (-3812,
    3455, -2816), (-380, 3440, 4735)), 3, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0202 : BasePool := (.node gPool2p15_pool15Part0200
    gPool2p15_pool15Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0203 : BasePool := (.node gPool2p15_pool15Part0199
    gPool2p15_pool15Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0204 : BasePool := (.node gPool2p15_pool15Part0196
    gPool2p15_pool15Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0205 : BasePool := (.leaf ⟨((5281, 2420, 808), (-1292,
    935,
    5644), (2200, -5260, 1375)), 3,
    2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0206 : BasePool := (.leaf ⟨((-4583, 3644, 340), (3356,
    3967,
    2720), (1460, 2320, -5185)), 3, 4, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0207 : BasePool := (.node gPool2p15_pool15Part0205
    gPool2p15_pool15Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0208 : BasePool := (.leaf ⟨((535, -5680, 1360), (-5072,
    -1129, -2720), (2896, -928, -5015)), 3, 4, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0209 : BasePool := (.leaf ⟨((-5209, -1988, 1820), (-1540,
    -1055, -5560), (2212, -5416, 415)), 3, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0210 : BasePool := (.node gPool2p15_pool15Part0208
    gPool2p15_pool15Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0211 : BasePool := (.node gPool2p15_pool15Part0207
    gPool2p15_pool15Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0212 : BasePool := (.leaf ⟨((-4993, 2524, 1760), (3076,
    4007, 2980), (80, 3460, -4735)), 3, 4, 7,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0213 : BasePool := (.leaf ⟨((5785, 620, -740), (52, 4289,
    4000), (964, -3952, 4225)), 3, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0214 : BasePool := (.node gPool2p15_pool15Part0212
    gPool2p15_pool15Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0215 : BasePool := (.leaf ⟨((4441, 2012, -3260), (-380,
    -4735, -3440), (-3812, 2816, -3455)), 3, 4, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0216 : BasePool := (.leaf ⟨((-4447, 1396, 3560), (-2804,
    -4903, -1580), (2600, -2900, 4385)), 3, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0217 : BasePool := (.node gPool2p15_pool15Part0215
    gPool2p15_pool15Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0218 : BasePool := (.node gPool2p15_pool15Part0214
    gPool2p15_pool15Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0219 : BasePool := (.node gPool2p15_pool15Part0211
    gPool2p15_pool15Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0220 : BasePool := (.node gPool2p15_pool15Part0204
    gPool2p15_pool15Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0221 : BasePool := (.leaf ⟨((4825, -1900, 2740), (-2188,
    -5441, 80), (2516, -1088, -5185)),
    3, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0222 : BasePool := (.leaf ⟨((-5185, -2720, -340), (2608,
    -5119, 1180), (-844, 892, 5735)), 3, 4,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0223 : BasePool := (.node gPool2p15_pool15Part0221
    gPool2p15_pool15Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0224 : BasePool := (.leaf ⟨((1535, 3196, -4672), (-5660,
    935, -1220), (80, 4828, 3329)), 3, 5,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0225 : BasePool := (.leaf ⟨((-1535, -4480, 3460), (5360,
    -2303, -604), (1820, 3004, 4697)), 3, 5, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0226 : BasePool := (.node gPool2p15_pool15Part0224
    gPool2p15_pool15Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0227 : BasePool := (.node gPool2p15_pool15Part0223
    gPool2p15_pool15Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0228 : BasePool := (.leaf ⟨((-5225, -208, 2656), (2000,
    -4169, 3608), (1760, 4120, 3785)), 3,
    5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0229 : BasePool := (.leaf ⟨((-4385, 2732, 2776), (-3820,
    -2201, -3868), (-760, -4700, 3425)), 3, 5, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0230 : BasePool := (.node gPool2p15_pool15Part0228
    gPool2p15_pool15Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0231 : BasePool := (.leaf ⟨((3815, 1276, 4268), (1540,
    4895,
    -2840), (-4180, 2968, 2849)), 3, 5, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0232 : BasePool := (.leaf ⟨((-2335, -2168, -4924), (4280,
    -4001, -268), (-3260, -3700, 3175)), 3, 5, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0233 : BasePool := (.node gPool2p15_pool15Part0231
    gPool2p15_pool15Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0234 : BasePool := (.node gPool2p15_pool15Part0230
    gPool2p15_pool15Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0235 : BasePool := (.node gPool2p15_pool15Part0227
    gPool2p15_pool15Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0236 : BasePool := (.leaf ⟨((4825, -2188, -2516), (-1900,
    -5441, 1088), (-2740, -80,
    -5185)), 3, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0237 : BasePool := (.leaf ⟨((4825, -1396, 3028), (-2740,
    1375, 5000), (-1900, -5528,
    479)), 3, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0238 : BasePool := (.node gPool2p15_pool15Part0236
    gPool2p15_pool15Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0239 : BasePool := (.leaf ⟨((5695, 128, 1396), (1360,
    -1921,
    -5372), (340, 5540,
    -1895)), 3, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0240 : BasePool := (.leaf ⟨((-5185, -980, -2560), (-2380,
    4327, 3164), (1360, 3836,
    -4223)), 3, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0241 : BasePool := (.node gPool2p15_pool15Part0239
    gPool2p15_pool15Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0242 : BasePool := (.node gPool2p15_pool15Part0238
    gPool2p15_pool15Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0243 : BasePool := (.leaf ⟨((4385, 3880, 340), (872,
    -479,
    -5780),
    (-3796, 4372, -935)), 4, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0244 : BasePool := (.leaf ⟨((3127, 2936, -4000), (-136,
    4777, 3400), (4960,
    -1720, 2615)), 4, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0245 : BasePool := (.node gPool2p15_pool15Part0243
    gPool2p15_pool15Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0246 : BasePool := (.leaf ⟨((-5719, -392, 1240), (-520,
    5815, -560), (-1192,
    -656, -5705)), 4, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0247 : BasePool := (.leaf ⟨((3967, 4256, 740), (4144,
    -4033,
    980), (1220, -140,
    -5735)), 4, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0248 : BasePool := (.node gPool2p15_pool15Part0246
    gPool2p15_pool15Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0249 : BasePool := (.node gPool2p15_pool15Part0245
    gPool2p15_pool15Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0250 : BasePool := (.node gPool2p15_pool15Part0242
    gPool2p15_pool15Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0251 : BasePool := (.node gPool2p15_pool15Part0235
    gPool2p15_pool15Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0252 : BasePool := (.node gPool2p15_pool15Part0220
    gPool2p15_pool15Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0253 : BasePool := (.node gPool2p15_pool15Part0189
    gPool2p15_pool15Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0254 : BasePool := (.node gPool2p15_pool15Part0126
    gPool2p15_pool15Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0255 : BasePool := (.leaf ⟨((3425,
    -4700, 760), (-3748, -3239, -3140), (2936, 1348, -4895)), 4, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0256 : BasePool := (.leaf ⟨((5185, 1580,
    2240), (1972, -5479, -700), (1904, 1372, -5375)), 4, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0257 : BasePool := (.node gPool2p15_pool15Part0255
    gPool2p15_pool15Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0258 : BasePool := (.leaf ⟨((-3545, -340,
    -4660), (-4652, -289, 3560), (-436, 5848, -95)), 4, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0259 : BasePool := (.leaf ⟨((-5209, -1988, -1820),
    (-1540, -1055, 5560), (-2212, 5416, 415)), 4, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0260 : BasePool := (.node gPool2p15_pool15Part0258
    gPool2p15_pool15Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0261 : BasePool := (.node gPool2p15_pool15Part0257
    gPool2p15_pool15Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0262 : BasePool := (.leaf ⟨((3647,
    -4496, 940), (1504, 2303, 5180), (-4340, -2980, 2585)), 4, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0263 : BasePool := (.leaf ⟨((4169, 208,
    4120), (-2000, 5225, 1760), (-3608, -2656, 3785)), 4, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0264 : BasePool := (.node gPool2p15_pool15Part0262
    gPool2p15_pool15Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0265 : BasePool := (.leaf ⟨((2335,
    4328, -3196), (4120, -3679, -1972), (-3460, -1460, -4505)), 4, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0266 : BasePool := (.leaf ⟨((5815,
    -136, 752), (-760, -425, 5800), (-80, -5848, -439)), 4, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0267 : BasePool := (.node gPool2p15_pool15Part0265
    gPool2p15_pool15Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0268 : BasePool := (.node gPool2p15_pool15Part0264
    gPool2p15_pool15Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0269 : BasePool := (.node gPool2p15_pool15Part0261
    gPool2p15_pool15Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0270 : BasePool := (.leaf ⟨((-3785, 2720, 3560), (1760,
    -3383, 4456), (4120, 3944, 1367)), 4, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0271 : BasePool := (.leaf ⟨((2215, -796, 5372), (-4540,
    -3455, 1360), (2980, -4672, -1921)), 4, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0272 : BasePool := (.node gPool2p15_pool15Part0270
    gPool2p15_pool15Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0273 : BasePool := (.leaf ⟨((-5735, 140, 1220), (-980,
    -4033, -4144), (740, -4256, 3967)), 4, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0274 : BasePool := (.leaf ⟨((4135,
    4100, -700), (-700, -287, -5816), (-4100, 4184, 287)), 4, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0275 : BasePool := (.node gPool2p15_pool15Part0273
    gPool2p15_pool15Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0276 : BasePool := (.node gPool2p15_pool15Part0272
    gPool2p15_pool15Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0277 : BasePool := (.leaf ⟨((-4135, 1900, 3700), (-3700,
    703, -4496), (-1900, -5504, 703)), 4, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0278 : BasePool := (.leaf ⟨((-1865, 80, -5560), (-4400,
    -3607, 1424), (-3400, 4624, 1207)), 4, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0279 : BasePool := (.node gPool2p15_pool15Part0277
    gPool2p15_pool15Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0280 : BasePool := (.leaf ⟨((4385, 760, 3820), (-3400,
    3553,
    3196), (-1900, -4604, 3097)), 4, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0281 : BasePool := (.leaf ⟨((5175,
    -2760, 0), (-2760, -5175, 0), (0, 0, -5865)), 0, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0282 : BasePool := (.node gPool2p15_pool15Part0280
    gPool2p15_pool15Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0283 : BasePool := (.node gPool2p15_pool15Part0279
    gPool2p15_pool15Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0284 : BasePool := (.node gPool2p15_pool15Part0276
    gPool2p15_pool15Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0285 : BasePool := (.node gPool2p15_pool15Part0269
    gPool2p15_pool15Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0286 : BasePool := (.leaf ⟨((1955, -5474, -782), (3910,
    1955, -3910), (3910, 782, 4301)), 4, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0287 : BasePool := (.leaf ⟨((5175, 0, 2760), (0, -5865,
    0),
    (2760, 0, -5175)), 0, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0288 : BasePool := (.node gPool2p15_pool15Part0286
    gPool2p15_pool15Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0289 : BasePool := (.leaf ⟨((115,
    -5290, 2530), (3910, 1955, 3910), (-4370, 1610, 3565)), 3, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0290 : BasePool := (.leaf ⟨((-3315, 1530,
    -4590), (4590, -765, -3570), (-1530, -5610, -765)), 0, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0291 : BasePool := (.node gPool2p15_pool15Part0289
    gPool2p15_pool15Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0292 : BasePool := (.node gPool2p15_pool15Part0288
    gPool2p15_pool15Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0293 : BasePool := (.leaf ⟨((-4131, 2142, -3570), (-3570,
    765, 4590), (2142, 5406, 765)), 0, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0294 : BasePool := (.leaf ⟨((-765,
    4590, -3570), (1530, -3315, -4590), (-5610, -1530, -765)), 0, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0295 : BasePool := (.node gPool2p15_pool15Part0293
    gPool2p15_pool15Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0296 : BasePool := (.leaf ⟨((765, 5814, -102), (-5610,
    765,
    1530), (1530, -102, 5661)), 0, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0297 : BasePool := (.leaf ⟨((-3315,
    1530, 4590), (-3978, -4029, -1530), (2754, -3978, 3315)), 0, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0298 : BasePool := (.node gPool2p15_pool15Part0296
    gPool2p15_pool15Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0299 : BasePool := (.node gPool2p15_pool15Part0295
    gPool2p15_pool15Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0300 : BasePool := (.node gPool2p15_pool15Part0292
    gPool2p15_pool15Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0301 : BasePool := (.leaf ⟨((935, -4420, 3740), (-5780,
    -935, 340), (340, -3740, -4505)), 1, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0302 : BasePool := (.leaf ⟨((-5405, 322, -2254), (1610,
    -3565, -4370), (-1610, -4646, 3197)), 2, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0303 : BasePool := (.node gPool2p15_pool15Part0301
    gPool2p15_pool15Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0304 : BasePool := (.leaf ⟨((5405, 1610, 1610), (-1610,
    5635, -230), (-1610, -230, 5635)), 1, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0305 : BasePool := (.leaf ⟨((3105, 4968, 276), (-2760,
    1449,
    4968), (4140, -2760, 3105)), 0, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0306 : BasePool := (.node gPool2p15_pool15Part0304
    gPool2p15_pool15Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0307 : BasePool := (.node gPool2p15_pool15Part0303
    gPool2p15_pool15Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0308 : BasePool := (.leaf ⟨((765, 4590, -3570), (-3570,
    3213, 3366), (4590, 1734, 3213)), 0, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0309 : BasePool := (.leaf ⟨((3427, 2714, -3910), (-4370,
    -115, -3910), (-1886, 5198, 1955)), 4, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0310 : BasePool := (.node gPool2p15_pool15Part0308
    gPool2p15_pool15Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0311 : BasePool := (.leaf ⟨((-2975, -1700, 4760), (3740,
    2975, 3400), (-3400, 4760, -425)), 2, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0312 : BasePool := (.leaf ⟨((935, 4420, 3740), (5780,
    -935,
    -340), (340, 3740, -4505)), 3, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0313 : BasePool := (.node gPool2p15_pool15Part0311
    gPool2p15_pool15Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0314 : BasePool := (.node gPool2p15_pool15Part0310
    gPool2p15_pool15Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0315 : BasePool := (.node gPool2p15_pool15Part0307
    gPool2p15_pool15Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0316 : BasePool := (.node gPool2p15_pool15Part0300
    gPool2p15_pool15Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0317 : BasePool := (.node gPool2p15_pool15Part0285
    gPool2p15_pool15Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0318 : BasePool := (.leaf ⟨((3105, 4140, -2760), (-4692,
    3519, 0), (1656, 2208, 5175)), 0,
    1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0319 : BasePool := (.leaf ⟨((2397, 4590, -2754), (-4590,
    3315, 1530), (2754, 1530, 4947)), 0, 2, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0320 : BasePool := (.node gPool2p15_pool15Part0318
    gPool2p15_pool15Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0321 : BasePool := (.leaf ⟨((-115, -5290, -2530), (1150,
    2461, -5198), (5750, -598, 989)), 1, 6, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0322 : BasePool := (.leaf ⟨((-765, -4590, -3570), (5406,
    765, -2142), (2142, -3570, 4131)), 0, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0323 : BasePool := (.node gPool2p15_pool15Part0321
    gPool2p15_pool15Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0324 : BasePool := (.node gPool2p15_pool15Part0320
    gPool2p15_pool15Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0325 : BasePool := (.leaf ⟨((1005, 4590, 3510), (-3510,
    3315, -3330), (-4590, -1530, 3315)), 0, 0,
    3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0326 : BasePool := (.leaf ⟨((-115, 5198, 2714), (3910,
    -1955, 3910), (4370, 1886, -3427)), 1, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0327 : BasePool := (.node gPool2p15_pool15Part0325
    gPool2p15_pool15Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0328 : BasePool := (.leaf ⟨((-5015, -544, 2992), (-2720,
    3383, -3944), (-1360, -4760, -3145)), 3, 6, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0329 : BasePool := (.leaf ⟨((2835, 4230, -2910), (3570,
    765,
    4590), (3690, -3990, -2205)), 0, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0330 : BasePool := (.node gPool2p15_pool15Part0328
    gPool2p15_pool15Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0331 : BasePool := (.node gPool2p15_pool15Part0327
    gPool2p15_pool15Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0332 : BasePool := (.node gPool2p15_pool15Part0324
    gPool2p15_pool15Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0333 : BasePool := (.leaf ⟨((-1955, -5474, 782), (-1610,
    1357, 5474), (-5290, 1610, -1955)),
    2, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0334 : BasePool := (.leaf ⟨((-935, -5644, -1292), (-5780,
    833, 544), (-340, 1360, -5695)), 3, 5, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0335 : BasePool := (.node gPool2p15_pool15Part0333
    gPool2p15_pool15Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0336 : BasePool := (.leaf ⟨((425, 5848, 136), (-4760,
    425,
    -3400), (-3400, 136, 4777)), 4, 6, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0337 : BasePool := (.leaf ⟨((4135, 700, -4100), (-1900,
    -4825, -2740), (-3700, 3260, -3175)), 1, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0338 : BasePool := (.node gPool2p15_pool15Part0336
    gPool2p15_pool15Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0339 : BasePool := (.node gPool2p15_pool15Part0335
    gPool2p15_pool15Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0340 : BasePool := (.leaf ⟨((1705, -2840, 4840), (760,
    -4895, -3140), (5560, 1540, -1055)), 1, 0,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0341 : BasePool := (.leaf ⟨((3455, 3440, -3260), (1360,
    3145, 4760), (4540, -3560, 1055)), 2, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0342 : BasePool := (.node gPool2p15_pool15Part0340
    gPool2p15_pool15Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0343 : BasePool := (.leaf ⟨((865, 4700, 3400), (100,
    3425,
    -4760), (-5800, 760, 425)), 3, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0344 : BasePool := (.leaf ⟨((675, 5490, 1950), (-5598,
    1155,
    -1314), (-1614, -1710, 5373)), 0, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0345 : BasePool := (.node gPool2p15_pool15Part0343
    gPool2p15_pool15Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0346 : BasePool := (.node gPool2p15_pool15Part0342
    gPool2p15_pool15Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0347 : BasePool := (.node gPool2p15_pool15Part0339
    gPool2p15_pool15Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0348 : BasePool := (.node gPool2p15_pool15Part0332
    gPool2p15_pool15Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0349 : BasePool := (.leaf ⟨((45, 5610, 1710), (-5310,
    765,
    -2370), (-2490, -1530, 5085)), 0,
    0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0350 : BasePool := (.leaf ⟨((-1155, 1710, 5490), (-3690,
    -4515, 630), (4410, -3330, 1965)), 0, 0, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0351 : BasePool := (.node gPool2p15_pool15Part0349
    gPool2p15_pool15Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0352 : BasePool := (.leaf ⟨((2465, 4760, -2380), (4760,
    -799, 3332), (2380, -3332, -4199)), 1, 6, 0,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0353 : BasePool := (.leaf ⟨((4505, 340, 3740), (-2516,
    -4063, 3400), (2788, -4216, -2975)), 3, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0354 : BasePool := (.node gPool2p15_pool15Part0352
    gPool2p15_pool15Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0355 : BasePool := (.node gPool2p15_pool15Part0351
    gPool2p15_pool15Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0356 : BasePool := (.leaf ⟨((2329, 5372, 340), (-4828,
    1921,
    2720), (2380, -1360, 5185)), 3, 1, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0357 : BasePool := (.leaf ⟨((5705, 560, -1240), (-560,
    -3905, -4340), (-1240, 4340, -3745)), 1, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0358 : BasePool := (.node gPool2p15_pool15Part0356
    gPool2p15_pool15Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0359 : BasePool := (.leaf ⟨((4825, 2740, 1900), (3260,
    -3175, -3700), (-700, 4100, -4135)), 1, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0360 : BasePool := (.leaf ⟨((865, 5800, 100), (3400,
    -425,
    -4760), (-4700, 760, -3425)), 1, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0361 : BasePool := (.node gPool2p15_pool15Part0359
    gPool2p15_pool15Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0362 : BasePool := (.node gPool2p15_pool15Part0358
    gPool2p15_pool15Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0363 : BasePool := (.node gPool2p15_pool15Part0355
    gPool2p15_pool15Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0364 : BasePool := (.leaf ⟨((-5015, 3040, -80), (2720,
    4415,
    -2740), (-1360, -2380, -5185)), 1, 0,
    18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0365 : BasePool := (.leaf ⟨((425, -760, 5800), (4760,
    3425,
    100), (-3400, 4700, 865)), 2, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0366 : BasePool := (.node gPool2p15_pool15Part0364
    gPool2p15_pool15Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0367 : BasePool := (.leaf ⟨((-3295, -4760, -940), (4840,
    -3145, -1040), (340, -1360, 5695)), 3, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0368 : BasePool := (.leaf ⟨((2465, -3080, 4340), (-4760,
    -3415, 280), (2380, -3640, -3935)), 3, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0369 : BasePool := (.node gPool2p15_pool15Part0367
    gPool2p15_pool15Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0370 : BasePool := (.node gPool2p15_pool15Part0366
    gPool2p15_pool15Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0371 : BasePool := (.leaf ⟨((-535, 1360, 5680), (-2320,
    5185, -1460), (-5360, -2380, 65)), 4, 0, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0372 : BasePool := (.leaf ⟨((-5085, 2370, -1710), (-1074,
    -4707, -3330), (-2718, -2574, 4515)), 0, 1, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0373 : BasePool := (.node gPool2p15_pool15Part0371
    gPool2p15_pool15Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0374 : BasePool := (.leaf ⟨((-675, 3510, 4650), (5562,
    -1005, 1566), (1734, 4590, -3213)), 0, 2, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0375 : BasePool := (.leaf ⟨((-45, -5310, 2490), (1998,
    -2355, -4986), (5514, 810, 1827)), 0, 2, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0376 : BasePool := (.node gPool2p15_pool15Part0374
    gPool2p15_pool15Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0377 : BasePool := (.node gPool2p15_pool15Part0373
    gPool2p15_pool15Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0378 : BasePool := (.node gPool2p15_pool15Part0370
    gPool2p15_pool15Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0379 : BasePool := (.node gPool2p15_pool15Part0363
    gPool2p15_pool15Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0380 : BasePool := (.node gPool2p15_pool15Part0348
    gPool2p15_pool15Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0381 : BasePool := (.node gPool2p15_pool15Part0317
    gPool2p15_pool15Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0382 : BasePool := (.leaf ⟨((675, -4650, -3510), (-4854,
    -2403, 2250), (-3222, 2646, -4125)), 0, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0383 : BasePool := (.leaf ⟨((4275, 3150, 2490), (-2754,
    4947,
    -1530), (-2922, -54, 5085)), 0, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0384 : BasePool := (.node gPool2p15_pool15Part0382
    gPool2p15_pool15Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0385 : BasePool := (.leaf ⟨((-5325, -2394, 558), (-2250,
    5283,
    1194), (-990, 870, -5715)), 0, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0386 : BasePool := (.leaf ⟨((765, -5610, -1530), (1290,
    -1341, 5562),
    (-5670, -1062, 1059)), 0, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0387 : BasePool := (.node gPool2p15_pool15Part0385
    gPool2p15_pool15Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0388 : BasePool := (.node gPool2p15_pool15Part0384
    gPool2p15_pool15Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0389 : BasePool := (.leaf ⟨((765, 2142, -5406), (-5310,
    -1965, -1530), (-2370, 5094, 1683)), 0, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0390 : BasePool := (.leaf ⟨((4275, -2034, 3462), (-3150,
    1437,
    4734), (-2490, -5310, -45)), 0, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0391 : BasePool := (.node gPool2p15_pool15Part0389
    gPool2p15_pool15Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0392 : BasePool := (.leaf ⟨((665, -4180, -4060), (-3572,
    -3521,
    3040), (-4604, 2128, -2945)), 1, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0393 : BasePool := (.leaf ⟨((4351, -80, -3932), (2368,
    4735,
    2524),
    (3140, -3460, 3545)), 1, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0394 : BasePool := (.node gPool2p15_pool15Part0392
    gPool2p15_pool15Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0395 : BasePool := (.node gPool2p15_pool15Part0391
    gPool2p15_pool15Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0396 : BasePool := (.node gPool2p15_pool15Part0388
    gPool2p15_pool15Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0397 : BasePool := (.leaf ⟨((-2465, -4760, 2380),
    (1624, 1825, 5332), (-5068, 2900, 551)), 1, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0398 : BasePool := (.leaf ⟨((-287, 700, -5816), (-4100,
    4135, 700), (4184, 4100, 287)), 1, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0399 : BasePool := (.node gPool2p15_pool15Part0397
    gPool2p15_pool15Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0400 : BasePool := (.leaf ⟨((-3785, -536, -4448), (-3560,
    3895, 2560), (2720, 4352, -2839)), 1, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0401 : BasePool := (.leaf ⟨((-2335, -5176, -1468), (5240,
    -1825, -1900), (1220, -2068, 5351)), 1, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0402 : BasePool := (.node gPool2p15_pool15Part0400
    gPool2p15_pool15Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0403 : BasePool := (.node gPool2p15_pool15Part0399
    gPool2p15_pool15Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0404 : BasePool := (.leaf ⟨((385, -2000,
    5500), (-3200, 4543, 1876), (-4900, -3124, -793)), 1, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0405 : BasePool := (.leaf ⟨((-2431, -3808,
    -3740), (-560, -3905, 4340), (-5308, 2156, 1255)), 2, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0406 : BasePool := (.node gPool2p15_pool15Part0404
    gPool2p15_pool15Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0407 : BasePool := (.leaf ⟨((1025, -5500,
    -1760), (1892, -1369, 5380), (-5456, -1508, 1535)), 2, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0408 : BasePool := (.leaf ⟨((-4415, -3860, 80),
    (1844, -2215, -5108), (3392, -3820, 2881)), 2, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0409 : BasePool := (.node gPool2p15_pool15Part0407
    gPool2p15_pool15Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0410 : BasePool := (.node gPool2p15_pool15Part0406
    gPool2p15_pool15Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0411 : BasePool := (.node gPool2p15_pool15Part0403
    gPool2p15_pool15Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0412 : BasePool := (.node gPool2p15_pool15Part0396
    gPool2p15_pool15Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0413 : BasePool := (.leaf ⟨((-1535, -3332, -4576),
    (-1820,
    -4199, 3668), (-5360, 2380, 65)), 2, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0414 : BasePool := (.leaf ⟨((-4825, 1052, -3164), (700,
    5761, 848), (3260, 320, -4865)), 2, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0415 : BasePool := (.node gPool2p15_pool15Part0413
    gPool2p15_pool15Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0416 : BasePool := (.leaf ⟨((415, 4792, 3356), (-1480,
    -3169, 4708), (5660, -1180, 985)), 2, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0417 : BasePool := (.leaf ⟨((857,
    1276, 5660), (1724, 5407, -1480), (-5540, 1880, 415)), 3, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0418 : BasePool := (.node gPool2p15_pool15Part0416
    gPool2p15_pool15Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0419 : BasePool := (.node gPool2p15_pool15Part0415
    gPool2p15_pool15Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0420 : BasePool := (.leaf ⟨((65, 4576, 3668), (-5360,
    1535,
    -1820), (-2380, -3332, 4199)), 3, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0421 : BasePool := (.leaf ⟨((1865, -4400, -3400), (-5360,
    -2377, 136), (-1480, 3064, -4777)), 3, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0422 : BasePool := (.node gPool2p15_pool15Part0420
    gPool2p15_pool15Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0423 : BasePool := (.leaf ⟨((-2585, -2980, 4340), (548,
    -4961, -3080), (5236, -952, 2465)), 4, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0424 : BasePool := (.leaf ⟨((935, 5380, 2140), (4828,
    -1921,
    2720), (3196, 1328, -4735)), 4, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0425 : BasePool := (.node gPool2p15_pool15Part0423
    gPool2p15_pool15Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0426 : BasePool := (.node gPool2p15_pool15Part0422
    gPool2p15_pool15Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0427 : BasePool := (.node gPool2p15_pool15Part0419
    gPool2p15_pool15Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0428 : BasePool := (.leaf ⟨((-1985, 5420, 1040), (-2060,
    -1753, 5204), (5120, 1396, 2497)), 4, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0429 : BasePool := (.leaf ⟨((5185, -340, 2720), (-2740,
    -473, 5164), (-80, -5836, -577)), 4, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0430 : BasePool := (.node gPool2p15_pool15Part0428
    gPool2p15_pool15Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0431 : BasePool := (.leaf ⟨((1955, -3910, -3910), (-782,
    -4301, 3910), (-5474, -782, -1955)), 1, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0432 : BasePool := (.leaf ⟨((-3565, 1610, -4370), (-3910,
    1955, 3910), (2530, 5290, -115)), 2, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0433 : BasePool := (.node gPool2p15_pool15Part0431
    gPool2p15_pool15Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0434 : BasePool := (.node gPool2p15_pool15Part0430
    gPool2p15_pool15Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0435 : BasePool := (.leaf ⟨((115, 5750, -1150), (5750,
    115,
    1150), (1150, -1150, -5635)), 4, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0436 : BasePool := (.leaf ⟨((4029, -1530, -3978), (3978,
    3315, 2754), (1530, -4590, 3315)), 0, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0437 : BasePool := (.node gPool2p15_pool15Part0435
    gPool2p15_pool15Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0438 : BasePool := (.leaf ⟨((-2465, 4760, -2380), (4760,
    3145, 1360), (2380, -1360, -5185)), 4, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0439 : BasePool := (.leaf ⟨((3315, -4590, 1530), (4590,
    2397, -2754), (1530, 2754, 4947)), 0, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0440 : BasePool := (.node gPool2p15_pool15Part0438
    gPool2p15_pool15Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0441 : BasePool := (.node gPool2p15_pool15Part0437
    gPool2p15_pool15Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0442 : BasePool := (.node gPool2p15_pool15Part0434
    gPool2p15_pool15Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0443 : BasePool := (.node gPool2p15_pool15Part0427
    gPool2p15_pool15Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0444 : BasePool := (.node gPool2p15_pool15Part0412
    gPool2p15_pool15Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0445 : BasePool := (.leaf ⟨((-425, -3400, -4760), (-136,
    4777, -3400), (5848, -136,
    -425)), 3, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0446 : BasePool := (.leaf ⟨((5325, -2250, 990), (990,
    4125,
    4050), (-2250, -3510, 4125)),
    0, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0447 : BasePool := (.node gPool2p15_pool15Part0445
    gPool2p15_pool15Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0448 : BasePool := (.leaf ⟨((-2431, 3740, -3808), (-4420,
    935, 3740), (2992, 4420, 2431)),
    1, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0449 : BasePool := (.leaf ⟨((2975, -4216, -2788), (-3400,
    -4063, 2516), (-3740, 340, -4505)), 1, 5,
    0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0450 : BasePool := (.node gPool2p15_pool15Part0448
    gPool2p15_pool15Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0451 : BasePool := (.node gPool2p15_pool15Part0447
    gPool2p15_pool15Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0452 : BasePool := (.leaf ⟨((-935, 3740, 4420), (4828,
    2975,
    -1496), (-3196, 3400,
    -3553)), 3, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0453 : BasePool := (.leaf ⟨((3785, 40, -4480), (-4120,
    2335,
    -3460), (1760, 5380, 1535)),
    3, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0454 : BasePool := (.node gPool2p15_pool15Part0452
    gPool2p15_pool15Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0455 : BasePool := (.leaf ⟨((5287, 2516, 340), (-2380,
    5185,
    -1360), (-884, 1088, 5695)),
    3, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0456 : BasePool := (.leaf ⟨((5185, -340, -2720), (2380,
    -2329, 4828), (-1360, -5372, -1921)), 3, 5,
    0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0457 : BasePool := (.node gPool2p15_pool15Part0455
    gPool2p15_pool15Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0458 : BasePool := (.node gPool2p15_pool15Part0454
    gPool2p15_pool15Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0459 : BasePool := (.node gPool2p15_pool15Part0451
    gPool2p15_pool15Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0460 : BasePool := (.leaf ⟨((-2835, 3690, 3570), (-2910,
    2205, -4590), (-4230,
    -3990, 765)), 0, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0461 : BasePool := (.leaf ⟨((5325, -990, -2250), (2250,
    4125, 3510), (990, -4050,
    4125)), 0, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0462 : BasePool := (.node gPool2p15_pool15Part0460
    gPool2p15_pool15Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0463 : BasePool := (.leaf ⟨((5185, 340, -2720), (-2380,
    -2329, -4828), (-1360,
    5372, -1921)), 1, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0464 : BasePool := (.leaf ⟨((1855, -4940, 2560), (4660,
    -95,
    -3560), (3040, 3160,
    3895)), 1, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0465 : BasePool := (.node gPool2p15_pool15Part0463
    gPool2p15_pool15Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0466 : BasePool := (.node gPool2p15_pool15Part0462
    gPool2p15_pool15Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0467 : BasePool := (.leaf ⟨((1985, 2060, -5120), (2420,
    -5215, -1160),
    (-4960, -1720, -2615)), 2, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0468 : BasePool := (.leaf ⟨((745, -3040, 4960), (-4960,
    -2945, -1060),
    (3040, -4060, -2945)), 3, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0469 : BasePool := (.node gPool2p15_pool15Part0467
    gPool2p15_pool15Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0470 : BasePool := (.leaf ⟨((3789, 3402, 2910), (3798,
    -4461, 270),
    (2370, 1710, -5085)), 0, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0471 : BasePool := (.leaf ⟨((5085, 270, 2910), (1710,
    4461,
    -3402), (-2370,
    3798, 3789)), 0, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0472 : BasePool := (.node gPool2p15_pool15Part0470
    gPool2p15_pool15Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0473 : BasePool := (.node gPool2p15_pool15Part0469
    gPool2p15_pool15Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0474 : BasePool := (.node gPool2p15_pool15Part0466
    gPool2p15_pool15Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0475 : BasePool := (.node gPool2p15_pool15Part0459
    gPool2p15_pool15Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0476 : BasePool := (.leaf ⟨((-2835, -1638, 4866),
    (3690, -4515, 630), (3570, 3366, 3213)), 0, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0477 : BasePool := (.leaf ⟨((-4275, 3882, -1026), (-3990,
    -4275, 450), (-450, 1026, 5757)), 0, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0478 : BasePool := (.node gPool2p15_pool15Part0476
    gPool2p15_pool15Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0479 : BasePool := (.leaf ⟨((675, 4650, -3510), (5490,
    675, 1950), (1950, -3510, -4275)), 0, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0480 : BasePool := (.leaf ⟨((-2205, 3690, -3990), (-2910,
    2835,
    4230), (4590, 3570, 765)), 0, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0481 : BasePool := (.node gPool2p15_pool15Part0479
    gPool2p15_pool15Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0482 : BasePool := (.node gPool2p15_pool15Part0478
    gPool2p15_pool15Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0483 : BasePool := (.leaf ⟨((-851, 4370, -3818), (5750,
    115, -1150), (-782, -3910, -4301)), 3, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0484 : BasePool := (.leaf ⟨((-425, -3400, 4760), (-136,
    4777,
    3400), (-5848, 136, -425)), 4, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0485 : BasePool := (.node gPool2p15_pool15Part0483
    gPool2p15_pool15Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0486 : BasePool := (.leaf ⟨((5695, 340, 1360), (-940,
    -3295,
    4760), (1040, -4840, -3145)), 1, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0487 : BasePool := (.leaf ⟨((2335, -3260, 4280), (-1220,
    -4865,
    -3040), (5240, 320, -2615)), 2, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0488 : BasePool := (.node gPool2p15_pool15Part0486
    gPool2p15_pool15Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0489 : BasePool := (.node gPool2p15_pool15Part0485
    gPool2p15_pool15Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0490 : BasePool := (.node gPool2p15_pool15Part0482
    gPool2p15_pool15Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0491 : BasePool := (.leaf ⟨((65, -2860,
    -5120), (5420, 1985, -1040), (2240, -4720, 2665)), 2, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0492 : BasePool := (.leaf ⟨((-415, -1880,
    5540), (-3640, -4265, -1720), (4580, -3560, -865)), 3, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0493 : BasePool := (.node gPool2p15_pool15Part0491
    gPool2p15_pool15Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0494 : BasePool := (.leaf ⟨((-2615,
    5240, -320), (4280, 2335, 3260), (3040, 1220, -4865)), 3, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0495 : BasePool := (.leaf ⟨((2259, -3138,
    4410), (-4638, 1341, 3330), (-2790, -4770, -1965)), 0, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0496 : BasePool := (.node gPool2p15_pool15Part0494
    gPool2p15_pool15Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0497 : BasePool := (.node gPool2p15_pool15Part0493
    gPool2p15_pool15Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0498 : BasePool := (.leaf ⟨((5379, 2322, 270), (2322,
    -5229,
    -1290), (-270, 1290, -5715)), 0, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0499 : BasePool := (.leaf ⟨((1965, -5490, -630), (-18,
    -675,
    5826), (-5526, -1950, -243)), 0, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0500 : BasePool := (.node gPool2p15_pool15Part0498
    gPool2p15_pool15Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0501 : BasePool := (.leaf ⟨((-2355, 810, 5310), (522,
    5805,
    -654), (-5346, 210, -2403)), 0, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0502 : BasePool := (.leaf ⟨((-3645,
    -1614, -4302), (-210, -5427, 2214), (-4590, 1530, 3315)), 0, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0503 : BasePool := (.node gPool2p15_pool15Part0501
    gPool2p15_pool15Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0504 : BasePool := (.node gPool2p15_pool15Part0500
    gPool2p15_pool15Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0505 : BasePool := (.node gPool2p15_pool15Part0497
    gPool2p15_pool15Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0506 : BasePool := (.node gPool2p15_pool15Part0490
    gPool2p15_pool15Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0507 : BasePool := (.node gPool2p15_pool15Part0475
    gPool2p15_pool15Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0508 : BasePool := (.node gPool2p15_pool15Part0444
    gPool2p15_pool15Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0509 : BasePool := (.node gPool2p15_pool15Part0381
    gPool2p15_pool15Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p15_pool15Part0510 : BasePool := (.node gPool2p15_pool15Part0254
    gPool2p15_pool15Part0509)

/-- Generated certificate root. -/
noncomputable def pool15 : BasePool := gPool2p15_pool15Part0510

theorem pool15_ok : poolValid 17 23 dirs17 dirs23 pool15 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
