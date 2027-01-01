/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p25 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool25` for the quad geo pool2p25 case. -/
noncomputable abbrev gPool2p25_pool25_part_0000 : BasePool := (.leaf ⟨((4419, -3570, -1458), (-2370,
    -765, -5310), (3042, 4590, -2019)), 0, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0001 : BasePool := (.leaf ⟨((1491, 5670, -162), (5670,
    -1485,
    210), (162, -210, -5859)), 0, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0002 : BasePool := (.node gPool2p25_pool25_part_0000
    gPool2p25_pool25_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0003 : BasePool := (.leaf ⟨((-3213, 3690, -3234), (-3366,
    1155,
    4662), (3570, 4410, 1485)), 0, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0004 : BasePool := (.leaf ⟨((4865, -2800, 1700), (-2800,
    -1975, 4760),
    (-1700, -4760, -2975)), 1, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0005 : BasePool := (.node gPool2p25_pool25_part_0003
    gPool2p25_pool25_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0006 : BasePool := (.node gPool2p25_pool25_part_0002
    gPool2p25_pool25_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0007 : BasePool := (.leaf ⟨((3455, 3440, 3260), (1360,
    3145, -4760), (-4540, 3560, 1055)), 1, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0008 : BasePool := (.leaf ⟨((-4385, -2900, -2600),
    (-1900,
    -1825, 5240), (-3400, 4760, 425)), 1, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0009 : BasePool := (.node gPool2p25_pool25_part_0007
    gPool2p25_pool25_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0010 : BasePool := (.leaf ⟨((1895, -5540, 340), (4340,
    1255, -3740), (3460, 1460, 4505)), 4, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0011 : BasePool := (.leaf ⟨((-4947, 2754, 1530), (1710,
    -45,
    5610), (2646, 5178, -765)), 0, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0012 : BasePool := (.node gPool2p25_pool25_part_0010
    gPool2p25_pool25_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0013 : BasePool := (.node gPool2p25_pool25_part_0009
    gPool2p25_pool25_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0014 : BasePool := (.node gPool2p25_pool25_part_0006
    gPool2p25_pool25_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0015 : BasePool := (.leaf ⟨((-3069, 1530,
    4758), (3510, -3315, 3330), (3558, 4590, 819)), 0, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0016 : BasePool := (.leaf ⟨((2637, 4770, 2166),
    (5166, -1965, -1962), (-870, 2790, -5085)), 0, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0017 : BasePool := (.node gPool2p25_pool25_part_0015
    gPool2p25_pool25_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0018 : BasePool := (.leaf ⟨((-675, 1734, 5562),
    (-4650, 3213, -1566), (-3510, -4590, 1005)), 0, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0019 : BasePool := (.leaf ⟨((-765, -5814, -102),
    (4230, -627, 4014), (-3990, 450, 4275)), 0, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0020 : BasePool := (.node gPool2p25_pool25_part_0018
    gPool2p25_pool25_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0021 : BasePool := (.node gPool2p25_pool25_part_0017
    gPool2p25_pool25_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0022 : BasePool := (.leaf ⟨((1395, -4158,
    -3894), (-990, -4125, 4050), (-5610, -306, -1683)), 0, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0023 : BasePool := (.leaf ⟨((-765, -5778,
    -654), (-4590, 1005, -3510), (3570, 54, -4653)), 0, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0024 : BasePool := (.node gPool2p25_pool25_part_0022
    gPool2p25_pool25_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0025 : BasePool := (.leaf ⟨((3315, -2754,
    -3978), (-4770, -1053, -3246), (810, 5070, -2835)), 0, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0026 : BasePool := (.leaf ⟨((2925, -4914, 1302),
    (3150, 573, -4914), (3990, 3150, 2925)), 0, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0027 : BasePool := (.node gPool2p25_pool25_part_0025
    gPool2p25_pool25_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0028 : BasePool := (.node gPool2p25_pool25_part_0024
    gPool2p25_pool25_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0029 : BasePool := (.node gPool2p25_pool25_part_0021
    gPool2p25_pool25_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0030 : BasePool := (.node gPool2p25_pool25_part_0014
    gPool2p25_pool25_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0031 : BasePool := (.leaf ⟨((-765, 5730, -990), (3570,
    1251,
    4482), (4590, -18, -3651)), 0, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0032 : BasePool := (.leaf ⟨((-385,
    -5500, 2000), (5500, -1025, -1760), (2000, 1760, 5225)), 1, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0033 : BasePool := (.node gPool2p25_pool25_part_0031
    gPool2p25_pool25_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0034 : BasePool := (.leaf ⟨((2975,
    5000, 740), (-3400, 2615, -4000), (-3740, 1600, 4225)), 1, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0035 : BasePool := (.leaf ⟨((-95, 4940,
    -3160), (4660, -1855, -3040), (-3560, -2560, -3895)), 4, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0036 : BasePool := (.node gPool2p25_pool25_part_0034
    gPool2p25_pool25_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0037 : BasePool := (.node gPool2p25_pool25_part_0033
    gPool2p25_pool25_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0038 : BasePool := (.leaf ⟨((-4653, -54, 3570), (3510,
    1005,
    4590), (-654, 5778, -765)), 0, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0039 : BasePool := (.leaf ⟨((2403,
    -5346, -210), (5310, 2355, 810), (-654, -522, 5805)), 0, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0040 : BasePool := (.node gPool2p25_pool25_part_0038
    gPool2p25_pool25_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0041 : BasePool := (.leaf ⟨((2349,
    -4518, 2910), (-1782, -3651, -4230), (5070, 810, -2835)), 0, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0042 : BasePool := (.leaf ⟨((-2355,
    4590, -2790), (3762, -765, -4434), (-3834, -3570, -2637)), 0, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0043 : BasePool := (.node gPool2p25_pool25_part_0041
    gPool2p25_pool25_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0044 : BasePool := (.node gPool2p25_pool25_part_0040
    gPool2p25_pool25_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0045 : BasePool := (.node gPool2p25_pool25_part_0037
    gPool2p25_pool25_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0046 : BasePool := (.leaf ⟨((-2733, 4230, 3006), (5094,
    2835, 642), (-990, 2910, -4995)), 0, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0047 : BasePool := (.leaf ⟨((5805, -810, -210), (522,
    2355,
    5346), (-654, -5310, 2403)), 0, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0048 : BasePool := (.node gPool2p25_pool25_part_0046
    gPool2p25_pool25_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0049 : BasePool := (.leaf ⟨((1155, -3690, -4410), (-5418,
    -2205, 426), (-1926, 3990, -3843)), 0, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0050 : BasePool := (.leaf ⟨((3699, -1710, -4218), (-1710,
    4515, -3330), (4218, 3330, 2349)), 0, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0051 : BasePool := (.node gPool2p25_pool25_part_0049
    gPool2p25_pool25_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0052 : BasePool := (.node gPool2p25_pool25_part_0048
    gPool2p25_pool25_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0053 : BasePool := (.leaf ⟨((-1341, 1290, 5562), (-5610,
    765, -1530), (-1062, -5670, 1059)), 0, 2,
    13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0054 : BasePool := (.leaf ⟨((819, 3558, 4590), (4758,
    -3069,
    1530), (3330, 3510, -3315)), 0, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0055 : BasePool := (.node gPool2p25_pool25_part_0053
    gPool2p25_pool25_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0056 : BasePool := (.leaf ⟨((-5757, 1026, 450), (450,
    4275,
    -3990), (-1026, -3882, -4275)), 0, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0057 : BasePool := (.leaf ⟨((-3213, 3234, 3690), (-3570,
    1485, -4410), (-3366, -4662, 1155)), 0, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0058 : BasePool := (.node gPool2p25_pool25_part_0056
    gPool2p25_pool25_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0059 : BasePool := (.node gPool2p25_pool25_part_0055
    gPool2p25_pool25_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0060 : BasePool := (.node gPool2p25_pool25_part_0052
    gPool2p25_pool25_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0061 : BasePool := (.node gPool2p25_pool25_part_0045
    gPool2p25_pool25_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0062 : BasePool := (.node gPool2p25_pool25_part_0030
    gPool2p25_pool25_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0063 : BasePool := (.leaf ⟨((-675, -5562, 1734), (-3510,
    -1005, -4590), (4650,
    -1566, -3213)), 0, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0064 : BasePool := (.leaf ⟨((-2835, 4542, -2394), (-210,
    -2835, -5130), (-5130,
    -2394, 1533)), 0, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0065 : BasePool := (.node gPool2p25_pool25_part_0063
    gPool2p25_pool25_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0066 : BasePool := (.leaf ⟨((-1965, -4410, -3330),
    (-2790,
    -2259, 4638),
    (-4770, 3138, -1341)), 0, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0067 : BasePool := (.leaf ⟨((-675, -5826, 18), (-1950,
    243,
    5526), (-5490,
    630, -1965)), 0, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0068 : BasePool := (.node gPool2p25_pool25_part_0066
    gPool2p25_pool25_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0069 : BasePool := (.node gPool2p25_pool25_part_0065
    gPool2p25_pool25_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0070 : BasePool := (.leaf ⟨((2835, -642, -5094), (2910,
    4995, 990),
    (4230, -3006, 2733)), 0, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0071 : BasePool := (.leaf ⟨((-1485, 5670, -210), (5670,
    1491, 162), (210,
    -162, -5859)), 0, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0072 : BasePool := (.node gPool2p25_pool25_part_0070
    gPool2p25_pool25_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0073 : BasePool := (.leaf ⟨((-3295, 4760, -940), (-4840,
    -3145, 1040), (340,
    1360, 5695)), 1, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0074 : BasePool := (.leaf ⟨((-1985, -5420, -1040), (2860,
    -65, -5120), (4720, -2240,
    2665)), 1, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0075 : BasePool := (.node gPool2p25_pool25_part_0073
    gPool2p25_pool25_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0076 : BasePool := (.node gPool2p25_pool25_part_0072
    gPool2p25_pool25_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0077 : BasePool := (.node gPool2p25_pool25_part_0069
    gPool2p25_pool25_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0078 : BasePool := (.leaf ⟨((-3987, -3834, -1950), (2250,
    -4125,
    3510), (-3666, 1638, 4275)), 0, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0079 : BasePool := (.leaf ⟨((-4125, 2250, 3510), (-2646,
    2403, -4650),
    (-3222, -4854, -675)), 0, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0080 : BasePool := (.node gPool2p25_pool25_part_0078
    gPool2p25_pool25_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0081 : BasePool := (.leaf ⟨((5569, -1808, 340), (1600,
    4225,
    -3740), (908, 3644, 4505)), 1, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0082 : BasePool := (.leaf ⟨((457, 5176, -2720), (5576,
    -1207, -1360),
    (-1760, -2480, -5015)), 1, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0083 : BasePool := (.node gPool2p25_pool25_part_0081
    gPool2p25_pool25_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0084 : BasePool := (.node gPool2p25_pool25_part_0080
    gPool2p25_pool25_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0085 : BasePool := (.leaf ⟨((737, -3784, -4420), (2216,
    -3937, 3740), (-5380, -2140, 935)), 1, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0086 : BasePool := (.leaf ⟨((991, 88, -5780), (-1480,
    -5665,
    -340), (-5588, 1516, -935)), 1, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0087 : BasePool := (.node gPool2p25_pool25_part_0085
    gPool2p25_pool25_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0088 : BasePool := (.leaf ⟨((3047, 4196, -2740), (-3196,
    4097,
    2720), (3860, 80, 4415)), 1, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0089 : BasePool := (.leaf ⟨((-3713, 16, 4540), (4384,
    1537,
    3580), (-1180,
    5660, -985)), 1, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0090 : BasePool := (.node gPool2p25_pool25_part_0088
    gPool2p25_pool25_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0091 : BasePool := (.node gPool2p25_pool25_part_0087
    gPool2p25_pool25_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0092 : BasePool := (.node gPool2p25_pool25_part_0084
    gPool2p25_pool25_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0093 : BasePool := (.node gPool2p25_pool25_part_0077
    gPool2p25_pool25_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0094 : BasePool := (.leaf ⟨((2201, -5332, -1060),
    (-2420, -1985, 4960), (-4868, -1424, -2945)), 1, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0095 : BasePool := (.leaf ⟨((2945, -3040, -4060),
    (2128, -3521, 4180), (-4604, -3572, -665)), 1, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0096 : BasePool := (.node gPool2p25_pool25_part_0094
    gPool2p25_pool25_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0097 : BasePool := (.leaf ⟨((1375, 2200, 5260),
    (-5192, 2719, 220), (-2356, -4708, 2585)), 1, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0098 : BasePool := (.leaf ⟨((-2615, -5120, -1160),
    (-4352, 2839, -2720), (2936, -352, -5065)), 1, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0099 : BasePool := (.node gPool2p25_pool25_part_0097
    gPool2p25_pool25_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0100 : BasePool := (.node gPool2p25_pool25_part_0096
    gPool2p25_pool25_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0101 : BasePool := (.leaf ⟨((1759,
    -4088, 3820), (-280, 3935, 4340), (-5588, -1484, 985)), 1, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0102 : BasePool := (.leaf ⟨((935, 5780,
    -340), (-4372, 479, -3880), (-3796, 872, 4385)), 1, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0103 : BasePool := (.node gPool2p25_pool25_part_0101
    gPool2p25_pool25_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0104 : BasePool := (.leaf ⟨((1759, -5588,
    280), (-3820, -985, 4340), (-4088, -1484, -3935)), 1, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0105 : BasePool := (.leaf ⟨((-289, 5780, -952),
    (3052, -665, -4964), (-5000, -740, -2975)), 1, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0106 : BasePool := (.node gPool2p25_pool25_part_0104
    gPool2p25_pool25_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0107 : BasePool := (.node gPool2p25_pool25_part_0103
    gPool2p25_pool25_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0108 : BasePool := (.node gPool2p25_pool25_part_0100
    gPool2p25_pool25_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0109 : BasePool := (.leaf ⟨((-1447, 4700, -3196), (4700,
    -865, -3400), (-3196, -3400, -3553)), 1, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0110 : BasePool := (.leaf ⟨((-3545, 4660, 340), (-436,
    95,
    -5848), (-4652, -3560, 289)), 1, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0111 : BasePool := (.node gPool2p25_pool25_part_0109
    gPool2p25_pool25_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0112 : BasePool := (.leaf ⟨((-479, -5780, -872), (-4372,
    935, -3796), (3880, 340, -4385)), 1, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0113 : BasePool := (.leaf ⟨((4447,
    -2600, -2804), (3560, 4385, 1580), (1396, -2900, 4903)), 1, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0114 : BasePool := (.node gPool2p25_pool25_part_0112
    gPool2p25_pool25_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0115 : BasePool := (.node gPool2p25_pool25_part_0111
    gPool2p25_pool25_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0116 : BasePool := (.leaf ⟨((-1055, 4840, -3140), (2104,
    3295, 4372), (5372, -340, -2329)), 1, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0117 : BasePool := (.leaf ⟨((3007,
    -4940, 976), (340, -935, -5780), (5024, 3020, -193)), 1, 2, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0118 : BasePool := (.node gPool2p25_pool25_part_0116
    gPool2p25_pool25_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0119 : BasePool := (.leaf ⟨((4681,
    -3440, 808), (-2992, -3145, 3944), (-1880, -3560, -4265)), 1, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0120 : BasePool := (.leaf ⟨((-1601,
    -5420, -1568), (5068, -665, -2876), (2480, -2140, 4865)), 1, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0121 : BasePool := (.node gPool2p25_pool25_part_0119
    gPool2p25_pool25_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0122 : BasePool := (.node gPool2p25_pool25_part_0118
    gPool2p25_pool25_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0123 : BasePool := (.node gPool2p25_pool25_part_0115
    gPool2p25_pool25_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0124 : BasePool := (.node gPool2p25_pool25_part_0108
    gPool2p25_pool25_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0125 : BasePool := (.node gPool2p25_pool25_part_0093
    gPool2p25_pool25_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0126 : BasePool := (.node gPool2p25_pool25_part_0062
    gPool2p25_pool25_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0127 : BasePool := (.leaf ⟨((-1601, -4400, 3532), (-5632,
    1025, -1276), (340, -3740,
    -4505)), 1, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0128 : BasePool := (.leaf ⟨((-1865, -5360, 1480), (-4496,
    535, -3728), (3272, -2320,
    -4279)), 1, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0129 : BasePool := (.node gPool2p25_pool25_part_0127
    gPool2p25_pool25_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0130 : BasePool := (.leaf ⟨((4183, -1880, -3656), (3560,
    4265, 1880), (2056,
    -3560, 4183)), 1, 2, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0131 : BasePool := (.leaf ⟨((-2023, 3260, 4436), (1700,
    4865, -2800), (-5236, 320,
    -2623)), 1, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0132 : BasePool := (.node gPool2p25_pool25_part_0130
    gPool2p25_pool25_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0133 : BasePool := (.node gPool2p25_pool25_part_0129
    gPool2p25_pool25_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0134 : BasePool := (.leaf ⟨((425, 5240, 2600), (136,
    -2615,
    5248), (5848,
    -320, -311)), 1, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0135 : BasePool := (.leaf ⟨((-4063, 3560, -2284), (3400,
    865, -4700), (-2516, -4580,
    -2663)), 1, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0136 : BasePool := (.node gPool2p25_pool25_part_0134
    gPool2p25_pool25_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0137 : BasePool := (.leaf ⟨((-2945, 4060, 3040), (-3332,
    -4199, 2380), (3824,
    -532, 4415)), 1, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0138 : BasePool := (.leaf ⟨((3239, -3052, -3820), (-4340,
    -3905, -560), (-2252, 3136,
    -4415)), 1, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0139 : BasePool := (.node gPool2p25_pool25_part_0137
    gPool2p25_pool25_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0140 : BasePool := (.node gPool2p25_pool25_part_0136
    gPool2p25_pool25_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0141 : BasePool := (.node gPool2p25_pool25_part_0133
    gPool2p25_pool25_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0142 : BasePool := (.leaf ⟨((-5471, 1228, 1720), (-1460,
    1255,
    -5540), (-1528, -5596, -865)), 1, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0143 : BasePool := (.leaf ⟨((-5015, -80, 3040), (-2992,
    -919,
    -4960), (544, -5792, 745)), 1, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0144 : BasePool := (.node gPool2p25_pool25_part_0142
    gPool2p25_pool25_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0145 : BasePool := (.leaf ⟨((-1921, -4672, -2980),
    (-1360,
    3455, -4540), (5372, -796, -2215)), 1, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0146 : BasePool := (.leaf ⟨((415, 5848, -164), (1880,
    -289,
    -5548), (-5540, 340, -1895)), 1, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0147 : BasePool := (.node gPool2p25_pool25_part_0145
    gPool2p25_pool25_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0148 : BasePool := (.node gPool2p25_pool25_part_0144
    gPool2p25_pool25_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0149 : BasePool := (.leaf ⟨((-3455, 544, 4708),
    (-1360, -5695, -340), (4540, -1292, 3481)), 1, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0150 : BasePool := (.leaf ⟨((2215, -1844, -5108),
    (3860, 4415, 80), (3820, -3392, 2881)), 1, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0151 : BasePool := (.node gPool2p25_pool25_part_0149
    gPool2p25_pool25_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0152 : BasePool := (.leaf ⟨((-5065, -352, 2936),
    (-2720, 2839, -4352), (-1160, -5120, -2615)), 1, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0153 : BasePool := (.leaf ⟨((-4225, 3644, 1808),
    (-3740, -4505, 340), (1600, -908, 5569)), 1, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0154 : BasePool := (.node gPool2p25_pool25_part_0152
    gPool2p25_pool25_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0155 : BasePool := (.node gPool2p25_pool25_part_0151
    gPool2p25_pool25_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0156 : BasePool := (.node gPool2p25_pool25_part_0148
    gPool2p25_pool25_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0157 : BasePool := (.node gPool2p25_pool25_part_0141
    gPool2p25_pool25_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0158 : BasePool := (.leaf ⟨((-935, 5644, -1292), (-4940,
    -95, 3160), (3020, 1592, 4769)), 1, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0159 : BasePool := (.leaf ⟨((-1535, -5360, -1820), (4480,
    -2303, 3004), (-3460, -604, 4697)), 1, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0160 : BasePool := (.node gPool2p25_pool25_part_0158
    gPool2p25_pool25_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0161 : BasePool := (.leaf ⟨((-1535, 4636, -3248), (-3460,
    1895, 4340), (4480, 3052, 2239)), 1, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0162 : BasePool := (.leaf ⟨((1921, 4828, 2720), (5380,
    -935,
    -2140), (-1328, 3196, -4735)), 2, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0163 : BasePool := (.node gPool2p25_pool25_part_0161
    gPool2p25_pool25_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0164 : BasePool := (.node gPool2p25_pool25_part_0160
    gPool2p25_pool25_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0165 : BasePool := (.leaf ⟨((4121, 3428, 2380), (-100,
    3425,
    -4760), (-4172, 3304, 2465)), 2, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0166 : BasePool := (.leaf ⟨((-4441, 3812, -380), (-3260,
    -3455, 3440), (2012, 2816, 4735)), 2, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0167 : BasePool := (.node gPool2p25_pool25_part_0165
    gPool2p25_pool25_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0168 : BasePool := (.leaf ⟨((-1705, -4840, -2840), (2728,
    1879, -4840), (4904, -2728, 1705)), 2, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0169 : BasePool := (.leaf ⟨((-4681, 1880, 2992), (808,
    -4265, 3944), (3440, 3560, 3145)), 2, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0170 : BasePool := (.node gPool2p25_pool25_part_0168
    gPool2p25_pool25_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0171 : BasePool := (.node gPool2p25_pool25_part_0167
    gPool2p25_pool25_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0172 : BasePool := (.node gPool2p25_pool25_part_0164
    gPool2p25_pool25_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0173 : BasePool := (.leaf ⟨((2023, -1700, -5236), (3260,
    4865, -320), (4436, -2800, 2623)), 2, 2,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0174 : BasePool := (.leaf ⟨((-4375, 2240, -3200), (1216,
    -3785, -4312), (-3712, -3880, 2359)), 2, 2, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0175 : BasePool := (.node gPool2p25_pool25_part_0173
    gPool2p25_pool25_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0176 : BasePool := (.leaf ⟨((95, -3160, -4940), (-5864,
    -95,
    -52), (-52, 4940, -3161)), 2, 2, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0177 : BasePool := (.leaf ⟨((-2377, 5360, 136), (4400,
    1865,
    3400), (3064, 1480, -4777)), 2, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0178 : BasePool := (.node gPool2p25_pool25_part_0176
    gPool2p25_pool25_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0179 : BasePool := (.node gPool2p25_pool25_part_0175
    gPool2p25_pool25_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0180 : BasePool := (.leaf ⟨((-599, 5560, -1768), (632,
    -1705, -5576), (-5800, -760, -425)), 2, 3,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0181 : BasePool := (.leaf ⟨((-1057, -4180, 3976), (5420,
    665, 2140), (-1976, 4060, 3743)), 2, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0182 : BasePool := (.node gPool2p25_pool25_part_0180
    gPool2p25_pool25_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0183 : BasePool := (.leaf ⟨((3241, 40, -4888), (1112,
    5705,
    784), (4760, -1360, 3145)), 2, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0184 : BasePool := (.leaf ⟨((-1865, -5360, -1480),
    (-4496,
    535, 3728), (-3272, 2320, -4279)), 2, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0185 : BasePool := (.node gPool2p25_pool25_part_0183
    gPool2p25_pool25_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0186 : BasePool := (.node gPool2p25_pool25_part_0182
    gPool2p25_pool25_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0187 : BasePool := (.node gPool2p25_pool25_part_0179
    gPool2p25_pool25_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0188 : BasePool := (.node gPool2p25_pool25_part_0172
    gPool2p25_pool25_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0189 : BasePool := (.node gPool2p25_pool25_part_0157
    gPool2p25_pool25_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0190 : BasePool := (.leaf ⟨((-1249, -3460, -4568),
    (-3068,
    -3545, 3524),
    (-4840, 3140, -1055)), 2, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0191 : BasePool := (.leaf ⟨((4735, -1760, -2980), (-3344,
    -1025, -4708),
    (892, 5500, -1831)), 2, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0192 : BasePool := (.node gPool2p25_pool25_part_0190
    gPool2p25_pool25_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0193 : BasePool := (.leaf ⟨((-1481, 1720, 5408), (4792,
    -2615, 2144),
    (3040, 4960, -745)), 2, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0194 : BasePool := (.leaf ⟨((3425, -100, -4760), (3428,
    4121, 2380), (3304,
    -4172, 2465)), 2, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0195 : BasePool := (.node gPool2p25_pool25_part_0193
    gPool2p25_pool25_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0196 : BasePool := (.node gPool2p25_pool25_part_0192
    gPool2p25_pool25_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0197 : BasePool := (.leaf ⟨((5159, -2212, -1700), (100,
    -3425,
    4760), (-2788, -4216, -2975)), 2, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0198 : BasePool := (.leaf ⟨((1895, 5540, 340), (5372,
    -1921,
    1360),
    (1396, -128, -5695)), 2, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0199 : BasePool := (.node gPool2p25_pool25_part_0197
    gPool2p25_pool25_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0200 : BasePool := (.leaf ⟨((3041, 3512, 3580), (520,
    -4385,
    3860),
    (4988, -1684, -2585)), 2, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0201 : BasePool := (.leaf ⟨((-1855, -2560, -4940),
    (-5552,
    511, 1820), (-364,
    5252, -2585)), 2, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0202 : BasePool := (.node gPool2p25_pool25_part_0200
    gPool2p25_pool25_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0203 : BasePool := (.node gPool2p25_pool25_part_0199
    gPool2p25_pool25_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0204 : BasePool := (.node gPool2p25_pool25_part_0196
    gPool2p25_pool25_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0205 : BasePool := (.leaf ⟨((-4135, -4132, -476), (-1820,
    2401, -5032), (3740, -3400, -2975)), 2, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0206 : BasePool := (.leaf ⟨((-2665, -4624, -2432), (1040,
    -3145, 4840), (-5120, 1768, 2249)), 2, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0207 : BasePool := (.node gPool2p25_pool25_part_0205
    gPool2p25_pool25_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0208 : BasePool := (.leaf ⟨((2975, -2788, 4216), (4900,
    2791, -1612), (-1240, 4340, 3745)), 2, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0209 : BasePool := (.leaf ⟨((-2135, 5416, -712), (-1240,
    -1225,
    -5600), (-5320, -1888, 1591)), 2, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0210 : BasePool := (.node gPool2p25_pool25_part_0208
    gPool2p25_pool25_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0211 : BasePool := (.node gPool2p25_pool25_part_0207
    gPool2p25_pool25_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0212 : BasePool := (.leaf ⟨((-5185, 2732, -224),
    (2380, 4249, -3268), (-1360, -2980, -4865)), 2, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0213 : BasePool := (.leaf ⟨((-2615, 4000, -3400),
    (4960, 3127, -136), (1720, -2936, -4777)), 2, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0214 : BasePool := (.node gPool2p25_pool25_part_0212
    gPool2p25_pool25_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0215 : BasePool := (.leaf ⟨((4135, -4100, -700),
    (700, -287, 5816), (-4100, -4184, 287)), 2, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0216 : BasePool := (.leaf ⟨((5215, -2060, -1720), (-2380,
    -5287, -884), (-1240, 1484, -5537)), 2, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0217 : BasePool := (.node gPool2p25_pool25_part_0215
    gPool2p25_pool25_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0218 : BasePool := (.node gPool2p25_pool25_part_0214
    gPool2p25_pool25_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0219 : BasePool := (.node gPool2p25_pool25_part_0211
    gPool2p25_pool25_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0220 : BasePool := (.node gPool2p25_pool25_part_0204
    gPool2p25_pool25_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0221 : BasePool := (.leaf ⟨((-385, 2000, 5500), (-5600,
    -1727, 236), (1700, -5236, 2023)), 2, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0222 : BasePool := (.leaf ⟨((4895, -2056, -2492), (2840,
    4895, 1540), (1540, -2492, 5081)), 2, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0223 : BasePool := (.node gPool2p25_pool25_part_0221
    gPool2p25_pool25_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0224 : BasePool := (.leaf ⟨((-935, -2756, -5092), (-3740,
    4225, -1600), (4420, 2992, -2431)), 2, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0225 : BasePool := (.leaf ⟨((-2465, 5068, -1624), (-2380,
    551, 5332), (4760, 2900, 1825)), 2, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0226 : BasePool := (.node gPool2p25_pool25_part_0224
    gPool2p25_pool25_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0227 : BasePool := (.node gPool2p25_pool25_part_0223
    gPool2p25_pool25_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0228 : BasePool := (.leaf ⟨((3145, 4760, 1360), (2072,
    -2729, 4760), (4496, -2072, -3145)), 3, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0229 : BasePool := (.leaf ⟨((-3295, 940, 4760), (3668,
    4249,
    1700), (-3176, 3932, -2975)), 3, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0230 : BasePool := (.node gPool2p25_pool25_part_0228
    gPool2p25_pool25_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0231 : BasePool := (.leaf ⟨((3175, 4100, 2740), (-4828,
    1921, 2720), (1004, -3728, 4415)), 3, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0232 : BasePool := (.leaf ⟨((-1855, 2560, 4940), (5552,
    511,
    1820), (364, 5252, -2585)), 3, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0233 : BasePool := (.node gPool2p25_pool25_part_0231
    gPool2p25_pool25_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0234 : BasePool := (.node gPool2p25_pool25_part_0230
    gPool2p25_pool25_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0235 : BasePool := (.node gPool2p25_pool25_part_0227
    gPool2p25_pool25_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0236 : BasePool := (.leaf ⟨((-1985, 5120, -2060), (-4912,
    -641, 3140), (2516, 2788, 4505)), 3, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0237 : BasePool := (.leaf ⟨((-1207, 4624, -3400), (-3824,
    1943, 4000), (4280, 3040, 2615)), 3, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0238 : BasePool := (.node gPool2p25_pool25_part_0236
    gPool2p25_pool25_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0239 : BasePool := (.leaf ⟨((-5735, 620, 1060), (1228,
    2879,
    4960), (4, 5072, -2945)), 3, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0240 : BasePool := (.leaf ⟨((-359, -2212, -5420), (700,
    5375, -2240), (5812, -784, -65)), 3, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0241 : BasePool := (.node gPool2p25_pool25_part_0239
    gPool2p25_pool25_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0242 : BasePool := (.node gPool2p25_pool25_part_0238
    gPool2p25_pool25_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0243 : BasePool := (.leaf ⟨((1375, 5000, 2740), (2888,
    -3041, 4100), (4916, 388, -3175)), 3, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0244 : BasePool := (.leaf ⟨((-5857, 124, -280), (-124,
    3943,
    4340), (280, 4340, -3935)), 3, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0245 : BasePool := (.node gPool2p25_pool25_part_0243
    gPool2p25_pool25_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0246 : BasePool := (.leaf ⟨((-95, -4660, -3560), (5492,
    -1319, 1580), (-2056, -3308, 4385)), 3, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0247 : BasePool := (.leaf ⟨((2377, -3064, -4400), (-136,
    4777, -3400), (5360, 1480, 1865)), 3, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0248 : BasePool := (.node gPool2p25_pool25_part_0246
    gPool2p25_pool25_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0249 : BasePool := (.node gPool2p25_pool25_part_0245
    gPool2p25_pool25_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0250 : BasePool := (.node gPool2p25_pool25_part_0242
    gPool2p25_pool25_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0251 : BasePool := (.node gPool2p25_pool25_part_0235
    gPool2p25_pool25_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0252 : BasePool := (.node gPool2p25_pool25_part_0220
    gPool2p25_pool25_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0253 : BasePool := (.node gPool2p25_pool25_part_0189
    gPool2p25_pool25_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0254 : BasePool := (.node gPool2p25_pool25_part_0126
    gPool2p25_pool25_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0255 : BasePool := (.leaf ⟨((1921, 128, -5540), (1360,
    -5695, 340),
    (-5372, -1396, -1895)), 3, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0256 : BasePool := (.leaf ⟨((-4631, 2000, 2992), (-2608,
    -5225, -544),
    (2480, -1760, 5015)), 3, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0257 : BasePool := (.node gPool2p25_pool25_part_0255
    gPool2p25_pool25_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0258 : BasePool := (.leaf ⟨((865, 5540, 1720), (5596,
    -1255,
    1228),
    (1528, 1460, -5471)), 3, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0259 : BasePool := (.leaf ⟨((5089, -2680, -1148), (-2648,
    -5215, 436),
    (-1220, 140, -5735)), 3, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0260 : BasePool := (.node gPool2p25_pool25_part_0258
    gPool2p25_pool25_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0261 : BasePool := (.node gPool2p25_pool25_part_0257
    gPool2p25_pool25_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0262 : BasePool := (.leaf ⟨((4777, -3400, 136), (-1720,
    -2615, -4960), (2936, 4000, -3127)), 3, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0263 : BasePool := (.leaf ⟨((1855, -4660, 3040), (916,
    -2905,
    -5012), (5488, 2060, -191)), 3, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0264 : BasePool := (.node gPool2p25_pool25_part_0262
    gPool2p25_pool25_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0265 : BasePool := (.leaf ⟨((-2615, 5240, -320), (-136,
    -425,
    -5848), (-5248, -2600, 311)), 3, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0266 : BasePool := (.leaf ⟨((799, 5180, 2632), (3332,
    -2585,
    4076),
    (4760, 940, -3295)), 3, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0267 : BasePool := (.node gPool2p25_pool25_part_0265
    gPool2p25_pool25_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0268 : BasePool := (.node gPool2p25_pool25_part_0264
    gPool2p25_pool25_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0269 : BasePool := (.node gPool2p25_pool25_part_0261
    gPool2p25_pool25_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0270 : BasePool := (.leaf ⟨((-1207, -4280, 3824),
    (3400, 2615, 4000), (-4624, 3040, 1943)), 3, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0271 : BasePool := (.leaf ⟨((577, 2720, 5164), (-80,
    -5185, 2740), (5836, -340, -473)), 3, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0272 : BasePool := (.node gPool2p25_pool25_part_0270
    gPool2p25_pool25_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0273 : BasePool := (.leaf ⟨((3127, -4000, -2936), (-4960,
    -2615, -1720), (-136, 3400, -4777)), 3, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0274 : BasePool := (.leaf ⟨((2791, -4900, 1612), (2788,
    2975,
    4216), (-4340, -1240, 3745)), 3, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0275 : BasePool := (.node gPool2p25_pool25_part_0273
    gPool2p25_pool25_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0276 : BasePool := (.node gPool2p25_pool25_part_0272
    gPool2p25_pool25_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0277 : BasePool := (.leaf ⟨((439, -5800, -752),
    (-5848, -425, -136), (80, 760, -5815)), 3, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0278 : BasePool := (.leaf ⟨((1537, -3580, 4384), (-5660,
    -985, 1180), (16, -4540, -3713)), 3, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0279 : BasePool := (.node gPool2p25_pool25_part_0277
    gPool2p25_pool25_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0280 : BasePool := (.leaf ⟨((-1057, -5420, 1976), (4180,
    665, 4060), (-3976, 2140, 3743)), 3, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0281 : BasePool := (.leaf ⟨((535, 5840, -80), (-5584,
    535,
    1712),
    (1712, -80, 5609)), 3, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0282 : BasePool := (.node gPool2p25_pool25_part_0280
    gPool2p25_pool25_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0283 : BasePool := (.node gPool2p25_pool25_part_0279
    gPool2p25_pool25_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0284 : BasePool := (.node gPool2p25_pool25_part_0276
    gPool2p25_pool25_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0285 : BasePool := (.node gPool2p25_pool25_part_0269
    gPool2p25_pool25_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0286 : BasePool := (.leaf ⟨((535, 5360, 2320),
    (4496, -1865, 3272), (3728, 1480, -4279)), 3, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0287 : BasePool := (.leaf ⟨((-457, -5120, -2824),
    (-1600, -2615, 5000), (-5624, 1160, -1193)), 3, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0288 : BasePool := (.node gPool2p25_pool25_part_0286
    gPool2p25_pool25_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0289 : BasePool := (.leaf ⟨((599, -632,
    -5800), (-5560, 1705, -760), (1768, 5576, -425)), 3, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0290 : BasePool := (.leaf ⟨((-1319, 5492, -1580),
    (-4660, -95, 3560), (3308, 2056, 4385)), 3, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0291 : BasePool := (.node gPool2p25_pool25_part_0289
    gPool2p25_pool25_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0292 : BasePool := (.node gPool2p25_pool25_part_0288
    gPool2p25_pool25_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0293 : BasePool := (.leaf ⟨((-3145, 1360,
    4760), (4912, 1559, 2800), (-616, 5488, -1975)), 3, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0294 : BasePool := (.leaf ⟨((-3905, 4340, -560),
    (3052, 3239, 3820), (3136, 2252, -4415)), 3, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0295 : BasePool := (.node gPool2p25_pool25_part_0293
    gPool2p25_pool25_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0296 : BasePool := (.leaf ⟨((65, -5120, -2860),
    (2992, -2431, 4420), (-5044, -1508, 2585)), 3, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0297 : BasePool := (.leaf ⟨((2399, 5068, -1720), (4660,
    -2905, -2060), (-2632, -524, -5215)), 3, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0298 : BasePool := (.node gPool2p25_pool25_part_0296
    gPool2p25_pool25_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0299 : BasePool := (.node gPool2p25_pool25_part_0295
    gPool2p25_pool25_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0300 : BasePool := (.node gPool2p25_pool25_part_0292
    gPool2p25_pool25_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0301 : BasePool := (.leaf ⟨((-4417,
    3856, 140), (544, 833, -5780), (-3820, -4340, -985)), 3, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0302 : BasePool := (.leaf ⟨((863, 3916,
    4280), (4084, 2663, -3260), (-4120, 3460, -2335)), 3, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0303 : BasePool := (.node gPool2p25_pool25_part_0301
    gPool2p25_pool25_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0304 : BasePool := (.leaf ⟨((-865,
    3400, 4700), (3400, -3553, 3196), (4700, 3196, -1447)), 3, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0305 : BasePool := (.leaf ⟨((5215, -1720,
    -2060), (-1240, -5537, 1484), (-2380, -884, -5287)), 3, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0306 : BasePool := (.node gPool2p25_pool25_part_0304
    gPool2p25_pool25_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0307 : BasePool := (.node gPool2p25_pool25_part_0303
    gPool2p25_pool25_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0308 : BasePool := (.leaf ⟨((2465, 5236, -952), (4340,
    -2585, -2980), (-3080, 548, -4961)), 3, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0309 : BasePool := (.leaf ⟨((-65,
    5120, 2860), (-5680, -767, 1244), (1460, -2756, 4967)), 3, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0310 : BasePool := (.node gPool2p25_pool25_part_0308
    gPool2p25_pool25_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0311 : BasePool := (.leaf ⟨((-5735,
    740, -980), (-1220, -3967, 4144), (-140, 4256, 4033)), 3, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0312 : BasePool := (.leaf ⟨((-3815, 308,
    4444), (2420, -4769, 2408), (3740, 3400, 2975)), 3, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0313 : BasePool := (.node gPool2p25_pool25_part_0311
    gPool2p25_pool25_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0314 : BasePool := (.node gPool2p25_pool25_part_0310
    gPool2p25_pool25_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0315 : BasePool := (.node gPool2p25_pool25_part_0307
    gPool2p25_pool25_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0316 : BasePool := (.node gPool2p25_pool25_part_0300
    gPool2p25_pool25_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0317 : BasePool := (.node gPool2p25_pool25_part_0285
    gPool2p25_pool25_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0318 : BasePool := (.leaf ⟨((5015, -2480, 1760), (-1360,
    1207, 5576), (-2720, -5176, 457)), 3, 5,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0319 : BasePool := (.leaf ⟨((-935, -5092, -2756), (4420,
    -2431, 2992), (-3740, -1600, 4225)), 3, 5, 18,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0320 : BasePool := (.node gPool2p25_pool25_part_0318
    gPool2p25_pool25_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0321 : BasePool := (.leaf ⟨((3815, -4268, -1276), (4180,
    2849, 2968), (-1540, -2840, 4895)), 3, 6,
    5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0322 : BasePool := (.leaf ⟨((-4385, -3796, -872), (340,
    935,
    -5780), (3880, -4372, -479)), 3, 6, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0323 : BasePool := (.node gPool2p25_pool25_part_0321
    gPool2p25_pool25_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0324 : BasePool := (.node gPool2p25_pool25_part_0320
    gPool2p25_pool25_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0325 : BasePool := (.leaf ⟨((1895, -164, -5548), (-5540,
    -415, -1880), (-340, 5848, -289)),
    3, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0326 : BasePool := (.leaf ⟨((-5735, 140, -1220), (-980,
    -4033, 4144), (-740, 4256, 3967)), 3, 6, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0327 : BasePool := (.node gPool2p25_pool25_part_0325
    gPool2p25_pool25_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0328 : BasePool := (.leaf ⟨((1055, -1988, -5416), (1540,
    -5209, 2212), (-5560, -1820, -415)), 3, 6,
    12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0329 : BasePool := (.leaf ⟨((2945, -5072, -4), (4960,
    2879,
    1228), (-1060, -620, 5735)), 3, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0330 : BasePool := (.node gPool2p25_pool25_part_0328
    gPool2p25_pool25_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0331 : BasePool := (.node gPool2p25_pool25_part_0327
    gPool2p25_pool25_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0332 : BasePool := (.node gPool2p25_pool25_part_0324
    gPool2p25_pool25_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0333 : BasePool := (.leaf ⟨((5185, -2608, 844), (-2720,
    -5119, 892), (340, -1180, -5735)),
    3, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0334 : BasePool := (.leaf ⟨((-1943, -4624, -3040),
    (-3824,
    -1207, 4280), (-4000, 3400, -2615)), 4,
    1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0335 : BasePool := (.node gPool2p25_pool25_part_0333
    gPool2p25_pool25_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0336 : BasePool := (.leaf ⟨((-2657, -5176, 740), (-5224,
    2593, -620), (220, -940, -5785)), 4,
    1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0337 : BasePool := (.leaf ⟨((2329, 5372, -340), (3140,
    -1055, 4840), (4372, -2104, -3295)), 4, 1, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0338 : BasePool := (.node gPool2p25_pool25_part_0336
    gPool2p25_pool25_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0339 : BasePool := (.node gPool2p25_pool25_part_0335
    gPool2p25_pool25_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0340 : BasePool := (.leaf ⟨((1559, 4912, 2800), (1360,
    -3145, 4760), (5488, -616, -1975)), 4,
    1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0341 : BasePool := (.leaf ⟨((-4505, 2060, 3140), (1972,
    5471, -760), (-3196, 472, -4895)), 4, 1, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0342 : BasePool := (.node gPool2p25_pool25_part_0340
    gPool2p25_pool25_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0343 : BasePool := (.leaf ⟨((-703, -5780, -704), (2420,
    -935, 5260), (-5296, 340, 2497)), 4, 2, 3,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0344 : BasePool := (.leaf ⟨((3425, -4760, 100), (3304,
    2465,
    4172), (-3428, -2380, 4121)), 4, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0345 : BasePool := (.node gPool2p25_pool25_part_0343
    gPool2p25_pool25_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0346 : BasePool := (.node gPool2p25_pool25_part_0342
    gPool2p25_pool25_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0347 : BasePool := (.node gPool2p25_pool25_part_0339
    gPool2p25_pool25_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0348 : BasePool := (.node gPool2p25_pool25_part_0332
    gPool2p25_pool25_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0349 : BasePool := (.leaf ⟨((-1433, -700, -5644), (2980,
    4865, -1360), (4844, -3200,
    -833)), 4, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0350 : BasePool := (.leaf ⟨((-2273, -5380, 536), (4540,
    -2215, -2980), (2936, -740, 5023)),
    4, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0351 : BasePool := (.node gPool2p25_pool25_part_0349
    gPool2p25_pool25_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0352 : BasePool := (.leaf ⟨((-457, 520, 5824), (520,
    -5815,
    560), (5824, 560, 407)), 4, 2,
    8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0353 : BasePool := (.leaf ⟨((2839, 2720, 4352), (-4448,
    3785, 536), (-2560, -3560, 3895)), 4, 2, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0354 : BasePool := (.node gPool2p25_pool25_part_0352
    gPool2p25_pool25_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0355 : BasePool := (.node gPool2p25_pool25_part_0351
    gPool2p25_pool25_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0356 : BasePool := (.leaf ⟨((5375, -2240, 700), (1904,
    5185,
    1972), (-1372, -1580, 5479)),
    4, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0357 : BasePool := (.leaf ⟨((3239, 3820, 3052), (2252,
    -4415, 3136), (4340, -560, -3905)), 4, 2,
    15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0358 : BasePool := (.node gPool2p25_pool25_part_0356
    gPool2p25_pool25_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0359 : BasePool := (.leaf ⟨((-2615, -4960, -1720), (2144,
    745, -5408), (4792, -3040, 1481)), 4,
    2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0360 : BasePool := (.leaf ⟨((-3383, 4760, -544), (-4760,
    -3415, -280), (-544, 280, 5833)), 4, 2, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0361 : BasePool := (.node gPool2p25_pool25_part_0359
    gPool2p25_pool25_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0362 : BasePool := (.node gPool2p25_pool25_part_0358
    gPool2p25_pool25_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0363 : BasePool := (.node gPool2p25_pool25_part_0355
    gPool2p25_pool25_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0364 : BasePool := (.leaf ⟨((5015, -1760, -2480), (544,
    5225, -2608), (2992, 2000,
    4631)), 4, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0365 : BasePool := (.leaf ⟨((-289, -3560, -4652), (-5848,
    -95, 436), (-340, 4660, -3545)),
    4, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0366 : BasePool := (.node gPool2p25_pool25_part_0364
    gPool2p25_pool25_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0367 : BasePool := (.leaf ⟨((3815, -3740, -2420), (-4444,
    -2975, -2408), (308, 3400,
    -4769)), 4, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0368 : BasePool := (.leaf ⟨((5185, -1360, -2380), (-2144,
    -5185, -1708), (-1708, 2380,
    -5081)), 4, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0369 : BasePool := (.node gPool2p25_pool25_part_0367
    gPool2p25_pool25_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0370 : BasePool := (.node gPool2p25_pool25_part_0366
    gPool2p25_pool25_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0371 : BasePool := (.leaf ⟨((-5759, 1040, -388), (-1088,
    -5695, 884),
    (-220, 940, 5785)), 4, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0372 : BasePool := (.leaf ⟨((3161, -4940, 52), (52, 95,
    5864), (-4940, -3160,
    95)), 4, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0373 : BasePool := (.node gPool2p25_pool25_part_0371
    gPool2p25_pool25_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0374 : BasePool := (.leaf ⟨((-1151, -4000, -4132), (2032,
    -4225, 3524), (-5380,
    -740, 2215)), 4, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0375 : BasePool := (.leaf ⟨((4505, 340, -3740), (-3244,
    3295, -3608), (1892, 4840,
    2719)), 4, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0376 : BasePool := (.node gPool2p25_pool25_part_0374
    gPool2p25_pool25_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0377 : BasePool := (.node gPool2p25_pool25_part_0373
    gPool2p25_pool25_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0378 : BasePool := (.node gPool2p25_pool25_part_0370
    gPool2p25_pool25_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0379 : BasePool := (.node gPool2p25_pool25_part_0363
    gPool2p25_pool25_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0380 : BasePool := (.node gPool2p25_pool25_part_0348
    gPool2p25_pool25_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0381 : BasePool := (.node gPool2p25_pool25_part_0317
    gPool2p25_pool25_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0382 : BasePool := (.leaf ⟨((1481, 3040,
    4792), (-5408, -745, 2144), (1720, -4960, 2615)), 4, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0383 : BasePool := (.leaf ⟨((3145, 3560, 3440),
    (-3944, 4265, -808), (-2992, -1880, 4681)), 4, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0384 : BasePool := (.node gPool2p25_pool25_part_0382
    gPool2p25_pool25_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0385 : BasePool := (.leaf ⟨((-1207, -4280,
    -3824), (3400, 2615, -4000), (4624, -3040, 1943)), 4, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0386 : BasePool := (.leaf ⟨((1313, 4216,
    -3860), (1816, -4063, -3820), (-5420, -340, -2215)), 4, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0387 : BasePool := (.node gPool2p25_pool25_part_0385
    gPool2p25_pool25_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0388 : BasePool := (.node gPool2p25_pool25_part_0384
    gPool2p25_pool25_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0389 : BasePool := (.leaf ⟨((4223, -4064, 220), (1936,
    1727,
    -5260), (3580, 3860, 2585)), 4, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0390 : BasePool := (.leaf ⟨((1375,
    -2200, -5260), (5192, 2719, 220), (2356, -4708, 2585)), 4, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0391 : BasePool := (.node gPool2p25_pool25_part_0389
    gPool2p25_pool25_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0392 : BasePool := (.leaf ⟨((-2329,
    4372, -3140), (-340, 3295, 4840), (5372, 2104, -1055)), 4, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0393 : BasePool := (.leaf ⟨((-4097, 4196,
    80), (3196, 3047, 3860), (2720, 2740, -4415)), 4, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0394 : BasePool := (.node gPool2p25_pool25_part_0392
    gPool2p25_pool25_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0395 : BasePool := (.node gPool2p25_pool25_part_0391
    gPool2p25_pool25_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0396 : BasePool := (.node gPool2p25_pool25_part_0388
    gPool2p25_pool25_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0397 : BasePool := (.leaf ⟨((-4415, 2720, -2740), (-80,
    4097, 4196), (3860, 3196, -3047)), 4, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0398 : BasePool := (.leaf ⟨((-865,
    -3560, -4580), (3400, -4063, 2516), (-4700, -2284, 2663)), 4, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0399 : BasePool := (.node gPool2p25_pool25_part_0397
    gPool2p25_pool25_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0400 : BasePool := (.leaf ⟨((1855, 5552, -364), (-2560,
    511,
    -5252), (-4940, 1820, 2585)), 4, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0401 : BasePool := (.leaf ⟨((-4385, 3512, -1684), (-520,
    -3041, -4988), (-3860, -3580, 2585)), 4, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0402 : BasePool := (.node gPool2p25_pool25_part_0400
    gPool2p25_pool25_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0403 : BasePool := (.node gPool2p25_pool25_part_0399
    gPool2p25_pool25_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0404 : BasePool := (.leaf ⟨((-1985, -5332, 1424), (2420,
    -2201, -4868), (4960, -1060, 2945)), 4, 5, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0405 : BasePool := (.leaf ⟨((-5785, 940, 220), (-620,
    -2593,
    -5224), (-740, -5176, 2657)), 4, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0406 : BasePool := (.node gPool2p25_pool25_part_0404
    gPool2p25_pool25_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0407 : BasePool := (.leaf ⟨((415, 1880, 5540), (1480,
    -5407,
    1724), (5660, 1276, -857)), 4, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0408 : BasePool := (.leaf ⟨((-3815, -4180, -1540), (2420,
    -3647, 3904), (-3740, 1904, 4097)), 4, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0409 : BasePool := (.node gPool2p25_pool25_part_0407
    gPool2p25_pool25_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0410 : BasePool := (.node gPool2p25_pool25_part_0406
    gPool2p25_pool25_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0411 : BasePool := (.node gPool2p25_pool25_part_0403
    gPool2p25_pool25_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0412 : BasePool := (.node gPool2p25_pool25_part_0396
    gPool2p25_pool25_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0413 : BasePool := (.leaf ⟨((-2465, -5320, 140), (4760,
    -2273, -2564), (2380, -964,
    5273)), 4, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0414 : BasePool := (.leaf ⟨((2975, 4828, -1496), (1700,
    679,
    5572), (4760, -3260, -1055)),
    4, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0415 : BasePool := (.node gPool2p25_pool25_part_0413
    gPool2p25_pool25_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0416 : BasePool := (.leaf ⟨((-535, -5072, 2896), (5680,
    -1129, -928), (1360, 2720, 5015)),
    4, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0417 : BasePool := (.leaf ⟨((-935, -5092, 2756), (4420,
    -2431, -2992), (3740, 1600, 4225)), 4, 6,
    17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0418 : BasePool := (.node gPool2p25_pool25_part_0416
    gPool2p25_pool25_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0419 : BasePool := (.node gPool2p25_pool25_part_0415
    gPool2p25_pool25_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0420 : BasePool := (.leaf ⟨((3145, -784, -4888), (1360,
    5705, -40), (4760, -1112,
    3241)), 4, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0421 : BasePool := (.leaf ⟨((3315, 3978, -2754), (-1530,
    4029, 3978), (4590, -1530,
    3315)), 0, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0422 : BasePool := (.node gPool2p25_pool25_part_0420
    gPool2p25_pool25_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0423 : BasePool := (.leaf ⟨((5185, 1088, -2516), (1360,
    -5695, 340), (-2380, -884,
    -5287)), 3, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0424 : BasePool := (.leaf ⟨((745, -4960, -3040), (-3040,
    -2945, 4060), (-4960, 1060,
    -2945)), 4, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0425 : BasePool := (.node gPool2p25_pool25_part_0423
    gPool2p25_pool25_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0426 : BasePool := (.node gPool2p25_pool25_part_0422
    gPool2p25_pool25_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0427 : BasePool := (.node gPool2p25_pool25_part_0419
    gPool2p25_pool25_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0428 : BasePool := (.leaf ⟨((799, -3332, 4760), (-3332,
    -4199,
    -2380), (4760, -2380, -2465)), 2, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0429 : BasePool := (.leaf ⟨((4505, -3196, 1972), (-3740,
    -4097,
    1904), (340, -2720, -5185)), 2, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0430 : BasePool := (.node gPool2p25_pool25_part_0428
    gPool2p25_pool25_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0431 : BasePool := (.leaf ⟨((385, 380, -5840), (-3460,
    4735,
    80), (4720, 3440, 535)), 3, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0432 : BasePool := (.leaf ⟨((-4275, 3990, 450), (-102,
    -765,
    5814), (4014,
    4230, 627)), 0, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0433 : BasePool := (.node gPool2p25_pool25_part_0431
    gPool2p25_pool25_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0434 : BasePool := (.node gPool2p25_pool25_part_0430
    gPool2p25_pool25_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0435 : BasePool := (.leaf ⟨((-985, 3580, -4540), (4340,
    -2585,
    -2980), (-3820, -3860, -2215)), 3, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0436 : BasePool := (.leaf ⟨((5015, 1360, -2720), (80,
    5185,
    2740),
    (3040, -2380, 4415)), 4, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0437 : BasePool := (.node gPool2p25_pool25_part_0435
    gPool2p25_pool25_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0438 : BasePool := (.leaf ⟨((-5661, 810, 1302), (1530,
    3315,
    4590),
    (-102, 4770, -3411)), 0, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0439 : BasePool := (.leaf ⟨((5427, 1614, -1530), (-210,
    -3645, -4590),
    (-2214, 4302, -3315)), 0, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0440 : BasePool := (.node gPool2p25_pool25_part_0438
    gPool2p25_pool25_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0441 : BasePool := (.node gPool2p25_pool25_part_0437
    gPool2p25_pool25_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0442 : BasePool := (.node gPool2p25_pool25_part_0434
    gPool2p25_pool25_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0443 : BasePool := (.node gPool2p25_pool25_part_0427
    gPool2p25_pool25_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0444 : BasePool := (.node gPool2p25_pool25_part_0412
    gPool2p25_pool25_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0445 : BasePool := (.leaf ⟨((-765,
    3570, -4590), (-4434, 2637, 2790), (3762, 3834, 2355)), 0, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0446 : BasePool := (.leaf ⟨((573, -4914,
    3150), (3150, 2925, 3990), (-4914, 1302, 2925)), 0, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0447 : BasePool := (.node gPool2p25_pool25_part_0445
    gPool2p25_pool25_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0448 : BasePool := (.leaf ⟨((765, 3570,
    -4590), (-5730, 1251, 18), (990, 4482, 3651)), 0, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0449 : BasePool := (.leaf ⟨((4385, -1580, 3560),
    (-340, 5185, 2720), (-3880, -2240, 3785)), 3, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0450 : BasePool := (.node gPool2p25_pool25_part_0448
    gPool2p25_pool25_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0451 : BasePool := (.node gPool2p25_pool25_part_0447
    gPool2p25_pool25_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0452 : BasePool := (.leaf ⟨((3645,
    -210, 4590), (-3678, -3645, 2754), (2754, -4590, -2397)), 0, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0453 : BasePool := (.leaf ⟨((-2835, -210,
    5130), (4542, -2835, 2394), (2394, 5130, 1533)), 0, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0454 : BasePool := (.node gPool2p25_pool25_part_0452
    gPool2p25_pool25_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0455 : BasePool := (.leaf ⟨((-675, -4650,
    3510), (1734, 3213, 4590), (-5562, 1566, 1005)), 0, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0456 : BasePool := (.leaf ⟨((-1025, -4400, 3740),
    (352, -3839, -4420), (5764, -548, 935)), 2, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0457 : BasePool := (.node gPool2p25_pool25_part_0455
    gPool2p25_pool25_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0458 : BasePool := (.node gPool2p25_pool25_part_0454
    gPool2p25_pool25_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0459 : BasePool := (.node gPool2p25_pool25_part_0451
    gPool2p25_pool25_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0460 : BasePool := (.leaf ⟨((311,
    320, 5848), (5248, -2615, -136), (2600, 5240, -425)), 2, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0461 : BasePool := (.leaf ⟨((4223, -1360,
    -3836), (2560, 5185, 980), (3164, -2380, 4327)), 2, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0462 : BasePool := (.node gPool2p25_pool25_part_0460
    gPool2p25_pool25_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0463 : BasePool := (.leaf ⟨((1895, 5540,
    340), (-164, 415, -5848), (-5548, 1880, 289)), 2, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0464 : BasePool := (.leaf ⟨((3097, 3820, -3196),
    (1900, -4385, -3400), (-4604, 760, -3553)), 2, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0465 : BasePool := (.node gPool2p25_pool25_part_0463
    gPool2p25_pool25_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0466 : BasePool := (.node gPool2p25_pool25_part_0462
    gPool2p25_pool25_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0467 : BasePool := (.leaf ⟨((-5065,
    -1480, 2560), (1480, 3127, 4736), (-2560, 4736, -2327)), 2, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0468 : BasePool := (.leaf ⟨((385, -2000,
    -5500), (-3200, 4543, -1876), (4900, 3124, -793)), 2, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0469 : BasePool := (.node gPool2p25_pool25_part_0467
    gPool2p25_pool25_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0470 : BasePool := (.leaf ⟨((-1447,
    -4700, -3196), (-4700, -865, 3400), (-3196, 3400, -3553)), 3, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0471 : BasePool := (.leaf ⟨((-799, 700,
    5768), (3332, 4825, -124), (-4760, 3260, -1055)), 3, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0472 : BasePool := (.node gPool2p25_pool25_part_0470
    gPool2p25_pool25_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0473 : BasePool := (.node gPool2p25_pool25_part_0469
    gPool2p25_pool25_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0474 : BasePool := (.node gPool2p25_pool25_part_0466
    gPool2p25_pool25_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0475 : BasePool := (.node gPool2p25_pool25_part_0459
    gPool2p25_pool25_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0476 : BasePool := (.leaf ⟨((-2527, 2680, -4564), (1160,
    5215, 2420), (5164, 140, -2777)), 3, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0477 : BasePool := (.leaf ⟨((2839, -352, -5120), (-2720,
    -5065, -1160), (-4352, 2936, -2615)), 3, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0478 : BasePool := (.node gPool2p25_pool25_part_0476
    gPool2p25_pool25_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0479 : BasePool := (.leaf ⟨((5185, -340, -2720), (-2740,
    -473, -5164), (80, 5836, -577)), 3, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0480 : BasePool := (.leaf ⟨((2615, 4384, 2888), (3040,
    -3895, 3160), (4280, 88, -4009)), 3, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0481 : BasePool := (.node gPool2p25_pool25_part_0479
    gPool2p25_pool25_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0482 : BasePool := (.node gPool2p25_pool25_part_0478
    gPool2p25_pool25_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0483 : BasePool := (.leaf ⟨((2975, 4216, -2788), (-1240,
    3745, 4340), (4900, -1612, 2791)), 3, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0484 : BasePool := (.leaf ⟨((2273, 5320, 964), (4760,
    -2465,
    2380), (2564, -140, -5273)), 4, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0485 : BasePool := (.node gPool2p25_pool25_part_0483
    gPool2p25_pool25_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0486 : BasePool := (.leaf ⟨((4223, -3164, 2560), (-3836,
    -4327, 980), (1360, -2380, -5185)), 4, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0487 : BasePool := (.leaf ⟨((-415, 2212, 5416), (-1820,
    -5209, 1988), (5560, -1540, 1055)), 4, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0488 : BasePool := (.node gPool2p25_pool25_part_0486
    gPool2p25_pool25_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0489 : BasePool := (.node gPool2p25_pool25_part_0485
    gPool2p25_pool25_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0490 : BasePool := (.node gPool2p25_pool25_part_0482
    gPool2p25_pool25_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0491 : BasePool := (.leaf ⟨((4735, -2980, 1760), (3460,
    4007, -2524), (80, 3076, 4993)), 4,
    5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0492 : BasePool := (.leaf ⟨((3145, 1360, 4760), (-2992,
    5015, 544), (-3944, -2720, 3383)), 2, 2, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0493 : BasePool := (.node gPool2p25_pool25_part_0491
    gPool2p25_pool25_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0494 : BasePool := (.leaf ⟨((-2465, -5320, -140), (4760,
    -2273, 2564), (-2380, 964, 5273)), 3, 6,
    17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0495 : BasePool := (.leaf ⟨((765, 5610, 1530), (-5178,
    -45,
    2754), (2646, -1710, 4947)), 0, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0496 : BasePool := (.node gPool2p25_pool25_part_0494
    gPool2p25_pool25_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0497 : BasePool := (.node gPool2p25_pool25_part_0493
    gPool2p25_pool25_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0498 : BasePool := (.leaf ⟨((-4131, -2142, -3570),
    (-2142,
    -3219, 4410), (-3570, 4410, 1485)), 0,
    4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0499 : BasePool := (.leaf ⟨((-5715, 102, -1314), (-1290,
    765, 5670), (270, 5814, -723)), 0, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0500 : BasePool := (.node gPool2p25_pool25_part_0498
    gPool2p25_pool25_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0501 : BasePool := (.leaf ⟨((-2975, 952, 4964), (3400,
    4639,
    1148), (-3740, 3460, -2905)), 2, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0502 : BasePool := (.leaf ⟨((3145, 3440, -3560), (2992,
    -4681, -1880), (-3944, -808, -4265)), 3, 4, 17,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0503 : BasePool := (.node gPool2p25_pool25_part_0501
    gPool2p25_pool25_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0504 : BasePool := (.node gPool2p25_pool25_part_0500
    gPool2p25_pool25_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0505 : BasePool := (.node gPool2p25_pool25_part_0497
    gPool2p25_pool25_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0506 : BasePool := (.node gPool2p25_pool25_part_0490
    gPool2p25_pool25_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0507 : BasePool := (.node gPool2p25_pool25_part_0475
    gPool2p25_pool25_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0508 : BasePool := (.node gPool2p25_pool25_part_0444
    gPool2p25_pool25_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0509 : BasePool := (.node gPool2p25_pool25_part_0381
    gPool2p25_pool25_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p25_pool25_part_0510 : BasePool := (.node gPool2p25_pool25_part_0254
    gPool2p25_pool25_part_0509)

/-- Generated certificate root. -/
noncomputable def pool25 : BasePool := gPool2p25_pool25_part_0510

theorem pool25_ok : poolValid 17 23 dirs17 dirs23 pool25 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
