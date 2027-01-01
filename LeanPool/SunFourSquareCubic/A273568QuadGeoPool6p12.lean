/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p12 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool12` for the quad geo pool6p12 case. -/
noncomputable abbrev gPool6p12_pool12Part0000 : BasePool := (.leaf ⟨((5695, 5704, 1828), (-1240,
    -1345, 8060), (5860, -5828, -71)), 1, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0001 : BasePool := (.leaf ⟨((-385, -5240, 6380), (8216,
    385,
    812), (-812, 6380, 5191)), 3, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0002 : BasePool := (.node gPool6p12_pool12Part0000
    gPool6p12_pool12Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0003 : BasePool := (.leaf ⟨((1865, -3440, 7280), (7280,
    3913,
    -16), (-3440, 6416, 3913)), 3, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0004 : BasePool := (.leaf ⟨((7295, 2824, -2668), (-3160,
    7615, -580),
    (2260, 1532, 7801)), 3, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0005 : BasePool := (.node gPool6p12_pool12Part0003
    gPool6p12_pool12Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0006 : BasePool := (.node gPool6p12_pool12Part0002
    gPool6p12_pool12Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0007 : BasePool := (.leaf ⟨((-2495, -7672, -1796),
    (-6440,
    3071, -4172), (4540, 140, -6905)), 3, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0008 : BasePool := (.leaf ⟨((5575, -4876, -3668), (140,
    -4865,
    6680), (-6100, -4568, -3199)), 3, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0009 : BasePool := (.node gPool6p12_pool12Part0007
    gPool6p12_pool12Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0010 : BasePool := (.leaf ⟨((-265, -5720, 5960), (1000,
    5897, 5704), (-8200, 904, 503)), 3, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0011 : BasePool := (.leaf ⟨((5695, 4508, -3944), (-5660,
    5831,
    -1508), (1960, 3740, 7105)), 3, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0012 : BasePool := (.node gPool6p12_pool12Part0010
    gPool6p12_pool12Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0013 : BasePool := (.node gPool6p12_pool12Part0009
    gPool6p12_pool12Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0014 : BasePool := (.node gPool6p12_pool12Part0006
    gPool6p12_pool12Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0015 : BasePool := (.leaf ⟨((4105, 440, 7160),
    (-3256, 7465, 1408), (-6392, -3520, 3881)), 4, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0016 : BasePool := (.leaf ⟨((511, 4280, 7052), (-8248,
    385, 364), (-140, -7060, 4295)), 4, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0017 : BasePool := (.node gPool6p12_pool12Part0015
    gPool6p12_pool12Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0018 : BasePool := (.leaf ⟨((1705, -3760, 7160), (-496,
    7255, 3928), (-8072, -1240, 1271)), 4, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0019 : BasePool := (.leaf ⟨((7097, -4196, 580), (3196,
    6047,
    4640), (-2780, -3760, 6815)), 4, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0020 : BasePool := (.node gPool6p12_pool12Part0018
    gPool6p12_pool12Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0021 : BasePool := (.node gPool6p12_pool12Part0017
    gPool6p12_pool12Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0022 : BasePool := (.leaf ⟨((-7775, 1568, 2324),
    (-2800, -4001, -6668), (-140, -7060, 4295)), 4, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0023 : BasePool := (.leaf ⟨((-7615, 2920, -1340),
    (-2360, -7423, -2764), (-2180, -2164, 7673)), 4, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0024 : BasePool := (.node gPool6p12_pool12Part0022
    gPool6p12_pool12Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0025 : BasePool := (.leaf ⟨((1865, -1616,
    7888), (3760, -6985, -2320), (7120, 4112, -841)), 4, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0026 : BasePool := (.leaf ⟨((-3745, 4144, -6092),
    (-640, 6625, 4900), (7340, 2692, -2681)), 4, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0027 : BasePool := (.node gPool6p12_pool12Part0025
    gPool6p12_pool12Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0028 : BasePool := (.node gPool6p12_pool12Part0024
    gPool6p12_pool12Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0029 : BasePool := (.node gPool6p12_pool12Part0021
    gPool6p12_pool12Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0030 : BasePool := (.node gPool6p12_pool12Part0014
    gPool6p12_pool12Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0031 : BasePool := (.leaf ⟨((4105, -5464, -4648), (3160,
    6185, -4480), (6440, 448, 5161)), 4, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0032 : BasePool := (.leaf ⟨((-7265, 2300, 3200), (3940,
    4103, 5996), (80, 6796, -4703)), 4, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0033 : BasePool := (.node gPool6p12_pool12Part0031
    gPool6p12_pool12Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0034 : BasePool := (.leaf ⟨((-2465, 116, -7888), (-7060,
    3655, 2260), (3520, 7412, -991)), 4, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0035 : BasePool := (.leaf ⟨((-3135, 6840, -3420), (6840,
    855, -4560), (-3420, -4560, -5985)), 0, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0036 : BasePool := (.node gPool6p12_pool12Part0034
    gPool6p12_pool12Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0037 : BasePool := (.node gPool6p12_pool12Part0033
    gPool6p12_pool12Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0038 : BasePool := (.leaf ⟨((7885, -1330, 2090), (2090,
    7315, -3230), (-1330, 3610, 7315)), 4, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0039 : BasePool := (.leaf ⟨((3625, 5800, -4640), (-5800,
    -1015, -5800), (-4640, 5800, 3625)), 1, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0040 : BasePool := (.node gPool6p12_pool12Part0038
    gPool6p12_pool12Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0041 : BasePool := (.leaf ⟨((1235, 4750, -6650), (6650,
    3325, 3610), (4750, -5890, -3325)), 4, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0042 : BasePool := (.leaf ⟨((3103, 4060, 6496), (4060,
    -6815, 2320), (6496, 2320, -4553)), 1, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0043 : BasePool := (.node gPool6p12_pool12Part0041
    gPool6p12_pool12Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0044 : BasePool := (.node gPool6p12_pool12Part0040
    gPool6p12_pool12Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0045 : BasePool := (.node gPool6p12_pool12Part0037
    gPool6p12_pool12Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0046 : BasePool := (.leaf ⟨((-2465, 6380, -4640), (-6380,
    1247, 5104), (4640, 5104, 4553)), 3, 6,
    9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0047 : BasePool := (.leaf ⟨((-1235, -8170, -190), (-6650,
    893, 4826), (-4750, 874, -6707)), 4, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0048 : BasePool := (.node gPool6p12_pool12Part0046
    gPool6p12_pool12Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0049 : BasePool := (.leaf ⟨((1725, -7650, -2610), (-6390,
    -2925, 4350), (-4950, 1110, -6525)), 0, 0, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0050 : BasePool := (.leaf ⟨((5985, -4560, 3420), (5472,
    5985, -1596), (-1596, 3420, 7353)), 0, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0051 : BasePool := (.node gPool6p12_pool12Part0049
    gPool6p12_pool12Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0052 : BasePool := (.node gPool6p12_pool12Part0048
    gPool6p12_pool12Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0053 : BasePool := (.leaf ⟨((265, 4120, -7160), (5960,
    4865,
    3020), (5720, -5260, -2815)), 1, 0,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0054 : BasePool := (.leaf ⟨((-1235, -190, 8170), (-4750,
    -6707, -874), (6650, -4826, 893)), 3, 6, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0055 : BasePool := (.node gPool6p12_pool12Part0053
    gPool6p12_pool12Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0056 : BasePool := (.leaf ⟨((2547, 6030, -5046), (7746,
    -2835, 522), (-1350, -4890, -6525)), 0, 3,
    13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0057 : BasePool := (.leaf ⟨((-435, -7290, -3870), (2610,
    3555, -6990), (7830, -1590, 2115)), 0, 0, 9,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0058 : BasePool := (.node gPool6p12_pool12Part0056
    gPool6p12_pool12Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0059 : BasePool := (.node gPool6p12_pool12Part0055
    gPool6p12_pool12Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0060 : BasePool := (.node gPool6p12_pool12Part0052
    gPool6p12_pool12Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0061 : BasePool := (.node gPool6p12_pool12Part0045
    gPool6p12_pool12Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0062 : BasePool := (.node gPool6p12_pool12Part0030
    gPool6p12_pool12Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0063 : BasePool := (.leaf ⟨((-3385, -7540, 20), (7420,
    -3335,
    -1460), (1340, -580, 8135)), 1, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0064 : BasePool := (.leaf ⟨((-2135, -6160, -5080), (4720,
    -5215, 4340),
    (-6440, -1780, 4865)), 4, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0065 : BasePool := (.node gPool6p12_pool12Part0063
    gPool6p12_pool12Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0066 : BasePool := (.leaf ⟨((2115, 7290, -3270), (7962,
    -2205, 234),
    (-666, -3210, -7587)), 0, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0067 : BasePool := (.leaf ⟨((-3459, -2610, -7038),
    (-7470,
    435, 3510),
    (-738, 7830, -2541)), 0, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0068 : BasePool := (.node gPool6p12_pool12Part0066
    gPool6p12_pool12Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0069 : BasePool := (.node gPool6p12_pool12Part0065
    gPool6p12_pool12Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0070 : BasePool := (.leaf ⟨((435, 3870, -7290), (6786,
    -4323,
    -1890), (-4698, -5886, -3405)), 0, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0071 : BasePool := (.leaf ⟨((-2835, -6510, 4230), (-1890,
    -3789,
    -7098), (7530, -3402, -189)), 0, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0072 : BasePool := (.node gPool6p12_pool12Part0070
    gPool6p12_pool12Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0073 : BasePool := (.leaf ⟨((385, 7060, -4280), (-364,
    4295,
    7052), (8248, -140, 511)), 1, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0074 : BasePool := (.leaf ⟨((-575, -7640, 3100), (-7736,
    -575, -2852),
    (2852, -3100, -7111)), 1, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0075 : BasePool := (.node gPool6p12_pool12Part0073
    gPool6p12_pool12Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0076 : BasePool := (.node gPool6p12_pool12Part0072
    gPool6p12_pool12Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0077 : BasePool := (.node gPool6p12_pool12Part0069
    gPool6p12_pool12Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0078 : BasePool := (.leaf ⟨((-3071, -6440, -4172),
    (-7672, 2495, 1796), (-140, 4540, -6905)), 1, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0079 : BasePool := (.leaf ⟨((-6535, -3020, 4060),
    (-2828, 7679, 1160), (-4196, -472, -7105)), 4, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0080 : BasePool := (.node gPool6p12_pool12Part0078
    gPool6p12_pool12Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0081 : BasePool := (.leaf ⟨((-2785, -7760, 580),
    (-160, 673, 8236), (-7780, 2764, -377)), 4, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0082 : BasePool := (.leaf ⟨((-7745, 1028, 2696), (1660,
    -4729, 6572), (2360, 6700, 4225)), 4, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0083 : BasePool := (.node gPool6p12_pool12Part0081
    gPool6p12_pool12Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0084 : BasePool := (.node gPool6p12_pool12Part0080
    gPool6p12_pool12Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0085 : BasePool := (.leaf ⟨((2495, 7876, 232),
    (5060, -1415, -6380), (-6040, 2068, -5249)), 4, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0086 : BasePool := (.leaf ⟨((2717, -4750, 6194),
    (7790, 1235, -2470), (494, 6650, 4883)), 1, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0087 : BasePool := (.node gPool6p12_pool12Part0085
    gPool6p12_pool12Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0088 : BasePool := (.leaf ⟨((5565, 4410, -4230),
    (990, 4995, 6510), (6030, -4890, 2835)), 0, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0089 : BasePool := (.leaf ⟨((5453, -5054, 3610), (5054,
    6403, 1330), (-3610, 1330, 7315)), 4, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0090 : BasePool := (.node gPool6p12_pool12Part0088
    gPool6p12_pool12Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0091 : BasePool := (.node gPool6p12_pool12Part0087
    gPool6p12_pool12Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0092 : BasePool := (.node gPool6p12_pool12Part0084
    gPool6p12_pool12Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0093 : BasePool := (.node gPool6p12_pool12Part0077
    gPool6p12_pool12Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0094 : BasePool := (.leaf ⟨((185, -6020, 5660), (-6740,
    -3385, -3380), (4780, -4540, -4985)), 3, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0095 : BasePool := (.leaf ⟨((3625, -1000, -7360), (-5800,
    4735, -3500), (4640, 6700, 1375)), 4, 0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0096 : BasePool := (.node gPool6p12_pool12Part0094
    gPool6p12_pool12Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0097 : BasePool := (.leaf ⟨((435, 3870, 7290), (-2610,
    -6861, 3798), (7830, -2502, 861)), 0, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0098 : BasePool := (.leaf ⟨((-2785, 7760, -580), (6320,
    2615, 4640), (4540, 1120, -6815)), 1, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0099 : BasePool := (.node gPool6p12_pool12Part0097
    gPool6p12_pool12Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0100 : BasePool := (.node gPool6p12_pool12Part0096
    gPool6p12_pool12Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0101 : BasePool := (.leaf ⟨((7677, -1386, 2730), (-2730,
    -6435, 4410), (1386, -4998, -6435)), 0, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0102 : BasePool := (.leaf ⟨((-5715, -5970, 90), (-5310,
    5139, 3702), (-2730, 2502, -7389)), 0, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0103 : BasePool := (.node gPool6p12_pool12Part0101
    gPool6p12_pool12Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0104 : BasePool := (.leaf ⟨((-2115, 7794, -1758), (5970,
    333, -5706), (-5310, -2730, -5715)), 0, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0105 : BasePool := (.leaf ⟨((435, 7290, -3870), (-7830,
    -861, -2502), (-2610, 3798, 6861)), 0, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0106 : BasePool := (.node gPool6p12_pool12Part0104
    gPool6p12_pool12Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0107 : BasePool := (.node gPool6p12_pool12Part0103
    gPool6p12_pool12Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0108 : BasePool := (.node gPool6p12_pool12Part0100
    gPool6p12_pool12Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0109 : BasePool := (.leaf ⟨((-6215, -2020, -5060), (5380,
    -3487, -5216), (-860, -7216,
    3937)), 3, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0110 : BasePool := (.leaf ⟨((-1975, -3968, -6976), (3200,
    6199, -4432), (7360, -3760, 55)),
    3, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0111 : BasePool := (.node gPool6p12_pool12Part0109
    gPool6p12_pool12Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0112 : BasePool := (.leaf ⟨((-4103, 2300, -6796), (-3940,
    -7265, -80), (-5996, 3200,
    4703)), 4, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0113 : BasePool := (.leaf ⟨((3625, 4640, -5800), (5536,
    2615, 5552), (4952, -6320, -1961)),
    4, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0114 : BasePool := (.node gPool6p12_pool12Part0112
    gPool6p12_pool12Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0115 : BasePool := (.node gPool6p12_pool12Part0111
    gPool6p12_pool12Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0116 : BasePool := (.leaf ⟨((-2135, 6440, -4720), (-7976,
    -1495, 1568), (368, 4960,
    6601)), 4, 3, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0117 : BasePool := (.leaf ⟨((5447, -1196, 6100), (6196,
    1697, -5200), (-500, 8000, 2015)),
    4, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0118 : BasePool := (.node gPool6p12_pool12Part0116
    gPool6p12_pool12Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0119 : BasePool := (.leaf ⟨((-2825, -6328, -4504),
    (-1400,
    5129, -6328), (7640, -1400,
    -2825)), 4, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0120 : BasePool := (.leaf ⟨((7615, -328, -3196), (-680,
    7871, -2428), (3140, 2500, 7225)),
    4, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0121 : BasePool := (.node gPool6p12_pool12Part0119
    gPool6p12_pool12Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0122 : BasePool := (.node gPool6p12_pool12Part0118
    gPool6p12_pool12Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0123 : BasePool := (.node gPool6p12_pool12Part0115
    gPool6p12_pool12Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0124 : BasePool := (.node gPool6p12_pool12Part0108
    gPool6p12_pool12Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0125 : BasePool := (.node gPool6p12_pool12Part0093
    gPool6p12_pool12Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0126 : BasePool := (.node gPool6p12_pool12Part0062
    gPool6p12_pool12Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0127 : BasePool := (.leaf ⟨((2695, 5204, 5828),
    (-6860, -1375, 4400), (3740, -6272, 3871)), 4, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0128 : BasePool := (.leaf ⟨((2755, -7714, 1102), (5510,
    2755, 5510), (-5510, -1102, 6061)), 3, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0129 : BasePool := (.node gPool6p12_pool12Part0127
    gPool6p12_pool12Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0130 : BasePool := (.leaf ⟨((435, -2610, -7830), (7830,
    -2349, 1218), (-2610, -7482, 2349)), 0, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0131 : BasePool := (.leaf ⟨((-855, 7752, -2736), (-6840,
    855,
    4560), (4560, 2736, 6327)), 0, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0132 : BasePool := (.node gPool6p12_pool12Part0130
    gPool6p12_pool12Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0133 : BasePool := (.node gPool6p12_pool12Part0129
    gPool6p12_pool12Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0134 : BasePool := (.leaf ⟨((-5249, 232, -6380),
    (-5800, -3625, 4640), (-2668, 7424, 2465)), 1, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0135 : BasePool := (.leaf ⟨((1015, 3944, -7192), (-1160,
    -7105, -4060), (-8120, 1508, -319)), 4, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0136 : BasePool := (.node gPool6p12_pool12Part0134
    gPool6p12_pool12Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0137 : BasePool := (.leaf ⟨((2835, 6510, -4230),
    (-4890, 4995, 4410), (6030, 990, 5565)), 0, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0138 : BasePool := (.leaf ⟨((-3325, -1102, -7486), (4750,
    6061, -3002), (5890, -5510, -1805)), 1, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0139 : BasePool := (.node gPool6p12_pool12Part0137
    gPool6p12_pool12Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0140 : BasePool := (.node gPool6p12_pool12Part0136
    gPool6p12_pool12Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0141 : BasePool := (.node gPool6p12_pool12Part0133
    gPool6p12_pool12Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0142 : BasePool := (.leaf ⟨((3059,
    -7562, 1330), (6650, 3325, 3610), (-3838, -266, 7315)), 4, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0143 : BasePool := (.leaf ⟨((3325, 7562,
    266), (6650, -3059, 3838), (3610, -1330, -7315)), 4, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0144 : BasePool := (.node gPool6p12_pool12Part0142
    gPool6p12_pool12Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0145 : BasePool := (.leaf ⟨((-1025, 8200,
    -140), (1000, 265, 8200), (8140, 1000, -1025)), 1, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0146 : BasePool := (.leaf ⟨((-3625, -4640, -5800),
    (7360, -1375, -3500), (1000, -6700, 4735)), 3, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0147 : BasePool := (.node gPool6p12_pool12Part0145
    gPool6p12_pool12Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0148 : BasePool := (.node gPool6p12_pool12Part0144
    gPool6p12_pool12Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0149 : BasePool := (.leaf ⟨((-1865,
    -3760, 7120), (-7280, -2335, -3140), (3440, -6980, -2785)), 3, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0150 : BasePool := (.leaf ⟨((5975,
    -4400, 3640), (-5200, -2015, 6100), (-2360, -6700, -4225)), 4, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0151 : BasePool := (.node gPool6p12_pool12Part0149
    gPool6p12_pool12Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0152 : BasePool := (.leaf ⟨((-4579, -4750, -4978),
    (-6878,
    3325, 3154), (190, 5890, -5795)), 1, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0153 : BasePool := (.leaf ⟨((1805, 1406, -7942), (7790,
    1805, 2090), (2090, -7942, -931)), 1, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0154 : BasePool := (.node gPool6p12_pool12Part0152
    gPool6p12_pool12Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0155 : BasePool := (.node gPool6p12_pool12Part0151
    gPool6p12_pool12Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0156 : BasePool := (.node gPool6p12_pool12Part0148
    gPool6p12_pool12Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0157 : BasePool := (.node gPool6p12_pool12Part0141
    gPool6p12_pool12Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0158 : BasePool := (.leaf ⟨((6265, 3500, -4100), (4100,
    -7175, 140), (-3500, -2140, -7175)),
    3, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0159 : BasePool := (.leaf ⟨((-385, -5240, 6380), (-4280,
    -5335, -4640), (7060, -3520, -2465)), 3,
    0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0160 : BasePool := (.node gPool6p12_pool12Part0158
    gPool6p12_pool12Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0161 : BasePool := (.leaf ⟨((6147, -2250, -5046), (-2454,
    -7875, 522), (-4950, 1110, -6525)),
    0, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0162 : BasePool := (.leaf ⟨((2465, -5356, 5792), (7540,
    -185, -3380), (2320, 6292, 4831)), 1, 5,
    19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0163 : BasePool := (.node gPool6p12_pool12Part0161
    gPool6p12_pool12Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0164 : BasePool := (.node gPool6p12_pool12Part0160
    gPool6p12_pool12Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0165 : BasePool := (.leaf ⟨((-2113, 1660, -7816), (-5060,
    -6535, -20), (-6184, 4780,
    2687)), 3, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0166 : BasePool := (.leaf ⟨((6665, 2008, -4456), (-680,
    -7081, -4208), (-4840, 3760,
    -5545)), 3, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0167 : BasePool := (.node gPool6p12_pool12Part0165
    gPool6p12_pool12Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0168 : BasePool := (.leaf ⟨((-1505, 7040, -4060), (-6416,
    1505, 4988), (4988,
    4060, 5191)), 4, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0169 : BasePool := (.leaf ⟨((-5249, 4232, -4780), (-5800,
    -575, 5860), (2668, 7076,
    3335)), 4, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0170 : BasePool := (.node gPool6p12_pool12Part0168
    gPool6p12_pool12Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0171 : BasePool := (.node gPool6p12_pool12Part0167
    gPool6p12_pool12Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0172 : BasePool := (.node gPool6p12_pool12Part0164
    gPool6p12_pool12Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0173 : BasePool := (.leaf ⟨((7105, 1160, -4060), (-4168,
    3199,
    -6380), (676, 7532, 3335)), 4, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0174 : BasePool := (.leaf ⟨((-5345, -1792, 6044), (-6160,
    3169, -4508),
    (-1340, -7420, -3385)), 4, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0175 : BasePool := (.node gPool6p12_pool12Part0173
    gPool6p12_pool12Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0176 : BasePool := (.leaf ⟨((8135, -1340, 580), (-1180,
    -7967,
    -1856), (860, 1744, -8033)), 4, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0177 : BasePool := (.leaf ⟨((-2615, 7136, 3248), (-7840,
    -2345,
    -1160), (-80, -3448, 7511)), 4, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0178 : BasePool := (.node gPool6p12_pool12Part0176
    gPool6p12_pool12Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0179 : BasePool := (.node gPool6p12_pool12Part0175
    gPool6p12_pool12Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0180 : BasePool := (.leaf ⟨((-505, -7316, -3812),
    (-4460, 3455, -6040), (6940, 1688, -4159)), 4, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0181 : BasePool := (.leaf ⟨((-4735, -4760, -4820),
    (680, -6185, 5440), (-6740, 2720, 3935)), 4, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0182 : BasePool := (.node gPool6p12_pool12Part0180
    gPool6p12_pool12Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0183 : BasePool := (.leaf ⟨((-6215, -2020,
    -5060), (-2540, 7865, -20), (4820, 1540, -6535)), 3, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0184 : BasePool := (.leaf ⟨((-435, -7830, -2610),
    (-7830, -435, 2610), (-2610, 2610, -7395)), 0, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0185 : BasePool := (.node gPool6p12_pool12Part0183
    gPool6p12_pool12Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0186 : BasePool := (.node gPool6p12_pool12Part0182
    gPool6p12_pool12Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0187 : BasePool := (.node gPool6p12_pool12Part0179
    gPool6p12_pool12Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0188 : BasePool := (.node gPool6p12_pool12Part0172
    gPool6p12_pool12Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0189 : BasePool := (.node gPool6p12_pool12Part0157
    gPool6p12_pool12Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0190 : BasePool := (.leaf ⟨((-1015, -5800, -5800), (5800,
    3625, -4640), (5800, -4640, 3625)), 1, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0191 : BasePool := (.leaf ⟨((-1015, 8120, 1160), (-1160,
    1015, -8120), (-8120, -1160, 1015)), 1, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0192 : BasePool := (.node gPool6p12_pool12Part0190
    gPool6p12_pool12Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0193 : BasePool := (.leaf ⟨((6815, 4060, -2320), (-580,
    -3335, -7540), (-4640, 6380, -2465)), 3, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0194 : BasePool := (.leaf ⟨((-1805, -5510, 5890), (-7790,
    2755, 190), (-2090, -5510, -5795)), 1, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0195 : BasePool := (.node gPool6p12_pool12Part0193
    gPool6p12_pool12Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0196 : BasePool := (.node gPool6p12_pool12Part0192
    gPool6p12_pool12Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0197 : BasePool := (.leaf ⟨((-2349, -1218, 7830), (7482,
    2349, 2610), (-2610, 7830, 435)), 0, 4,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0198 : BasePool := (.leaf ⟨((435, -4698, -6786), (-2610,
    -6525, 4350), (-7830, 1914, -1827)), 0, 6, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0199 : BasePool := (.node gPool6p12_pool12Part0197
    gPool6p12_pool12Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0200 : BasePool := (.leaf ⟨((435, -7830, 2610), (2610,
    -2349, -7482), (7830, 1218, 2349)), 0, 5, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0201 : BasePool := (.leaf ⟨((2755, 5510, 5510), (-190,
    -5795, 5890), (7790, -2090, -1805)), 4, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0202 : BasePool := (.node gPool6p12_pool12Part0200
    gPool6p12_pool12Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0203 : BasePool := (.node gPool6p12_pool12Part0199
    gPool6p12_pool12Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0204 : BasePool := (.node gPool6p12_pool12Part0196
    gPool6p12_pool12Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0205 : BasePool := (.leaf ⟨((-4031, -580, 7192), (4292,
    -6815, 1856), (5800, 4640, 3625)),
    3, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0206 : BasePool := (.leaf ⟨((-841, 2320, -7888), (7888,
    2465, -116), (2320, -7540, -2465)), 3, 2,
    19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0207 : BasePool := (.node gPool6p12_pool12Part0205
    gPool6p12_pool12Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0208 : BasePool := (.leaf ⟨((6003, 2610, -5046), (-3654,
    7395, -522), (4350, 2610, 6525)), 0, 2,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0209 : BasePool := (.leaf ⟨((3625, -4640, 5800), (-1856,
    -6815, -4292), (7192, 580, -4031)), 1, 3, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0210 : BasePool := (.node gPool6p12_pool12Part0208
    gPool6p12_pool12Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0211 : BasePool := (.node gPool6p12_pool12Part0207
    gPool6p12_pool12Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0212 : BasePool := (.leaf ⟨((-3625, -1856, 7192), (-4640,
    6815, -580), (-5800, -4292,
    -4031)), 4, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0213 : BasePool := (.leaf ⟨((-6525, -5046, -522), (4350,
    -6003, 3654), (-2610, 2610,
    7395)), 0, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0214 : BasePool := (.node gPool6p12_pool12Part0212
    gPool6p12_pool12Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0215 : BasePool := (.leaf ⟨((-1805, 3002, -7486), (-5510,
    -6061, -1102), (-5890,
    4750, 3325)), 4, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0216 : BasePool := (.leaf ⟨((2115, -7830, 1590), (3870,
    -435, -7290), (6990, 2610,
    3555)), 0, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0217 : BasePool := (.node gPool6p12_pool12Part0215
    gPool6p12_pool12Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0218 : BasePool := (.node gPool6p12_pool12Part0214
    gPool6p12_pool12Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0219 : BasePool := (.node gPool6p12_pool12Part0211
    gPool6p12_pool12Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0220 : BasePool := (.node gPool6p12_pool12Part0204
    gPool6p12_pool12Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0221 : BasePool := (.leaf ⟨((-435, 7290, -3870), (-2610,
    3555, 6990), (7830, 1590, 2115)), 0, 0, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0222 : BasePool := (.leaf ⟨((3325, -7562, -266), (-6650,
    -3059,
    3838), (-3610, -1330, -7315)), 1, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0223 : BasePool := (.node gPool6p12_pool12Part0221
    gPool6p12_pool12Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0224 : BasePool := (.leaf ⟨((1537, -8120, -116), (5800,
    1015,
    5800), (-5684, -1160, 5887)), 1, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0225 : BasePool := (.leaf ⟨((-915, -630, -8190), (-6930,
    -4365, 1110),
    (-4410, 6990, -45)), 0, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0226 : BasePool := (.node gPool6p12_pool12Part0224
    gPool6p12_pool12Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0227 : BasePool := (.node gPool6p12_pool12Part0223
    gPool6p12_pool12Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0228 : BasePool := (.leaf ⟨((-6525, -4350, -2610),
    (-1110,
    -2925, 7650), (-4950, 6390, 1725)), 0, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0229 : BasePool := (.leaf ⟨((-5149, -5510, -3382), (6118,
    -2755, -4826), (2090, -5510, 5795)), 3, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0230 : BasePool := (.node gPool6p12_pool12Part0228
    gPool6p12_pool12Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0231 : BasePool := (.leaf ⟨((1805, -2090, 7790), (874,
    -7885, -2318), (8018, 1330, -1501)), 3, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0232 : BasePool := (.leaf ⟨((3885, -5670, -4590), (270,
    -5085,
    6510), (-7290, -3210, -2205)), 0, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0233 : BasePool := (.node gPool6p12_pool12Part0231
    gPool6p12_pool12Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0234 : BasePool := (.node gPool6p12_pool12Part0230
    gPool6p12_pool12Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0235 : BasePool := (.node gPool6p12_pool12Part0227
    gPool6p12_pool12Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0236 : BasePool := (.leaf ⟨((3135, 1368,
    -7524), (-6840, -3135, -3420), (-3420, 7524, -57)), 0, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0237 : BasePool := (.leaf ⟨((-1015, -7192,
    3944), (-8120, 319, -1508), (1160, -4060, -7105)), 1, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0238 : BasePool := (.node gPool6p12_pool12Part0236
    gPool6p12_pool12Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0239 : BasePool := (.leaf ⟨((-1485, 4050,
    -7050), (4950, -5235, -4050), (-6450, -4950, -1485)), 0, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0240 : BasePool := (.leaf ⟨((3885, 5670,
    -4590), (-270, -5085, -6510), (-7290, 3210, -2205)), 0, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0241 : BasePool := (.node gPool6p12_pool12Part0239
    gPool6p12_pool12Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0242 : BasePool := (.node gPool6p12_pool12Part0238
    gPool6p12_pool12Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0243 : BasePool := (.leaf ⟨((-4365, -5970, 3690), (3270,
    2115, 7290), (-6210, 5310, 1245)), 0, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0244 : BasePool := (.leaf ⟨((2835, -6510, 4230), (4890,
    4995, 4410), (-6030, 990, 5565)), 0, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0245 : BasePool := (.node gPool6p12_pool12Part0243
    gPool6p12_pool12Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0246 : BasePool := (.leaf ⟨((45, 1110, 8190), (6990,
    4365,
    -630), (-4410, 6930, -915)), 0, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0247 : BasePool := (.leaf ⟨((-265,
    7160, -4120), (5720, -2815, -5260), (-5960, -3020, -4865)), 1, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0248 : BasePool := (.node gPool6p12_pool12Part0246
    gPool6p12_pool12Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0249 : BasePool := (.node gPool6p12_pool12Part0245
    gPool6p12_pool12Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0250 : BasePool := (.node gPool6p12_pool12Part0242
    gPool6p12_pool12Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0251 : BasePool := (.node gPool6p12_pool12Part0235
    gPool6p12_pool12Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0252 : BasePool := (.node gPool6p12_pool12Part0220
    gPool6p12_pool12Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0253 : BasePool := (.node gPool6p12_pool12Part0189
    gPool6p12_pool12Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0254 : BasePool := (.node gPool6p12_pool12Part0126
    gPool6p12_pool12Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0255 : BasePool := (.leaf ⟨((-4295, -140, 7060), (3940,
    -6905, 2260), (5860,
    4540, 3655)), 1, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0256 : BasePool := (.leaf ⟨((7255, 3440, 1960), (-3760,
    4705, 5660), (1240, -5860,
    5695)), 3, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0257 : BasePool := (.node gPool6p12_pool12Part0255
    gPool6p12_pool12Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0258 : BasePool := (.leaf ⟨((1505, -8060, 1040), (-8060,
    -1345, 1240), (-1040,
    -1240, -8105)), 3, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0259 : BasePool := (.leaf ⟨((3655, -7060, 2260), (5860,
    4295, 3940), (-4540, -140,
    6905)), 3, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0260 : BasePool := (.node gPool6p12_pool12Part0258
    gPool6p12_pool12Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0261 : BasePool := (.node gPool6p12_pool12Part0257
    gPool6p12_pool12Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0262 : BasePool := (.leaf ⟨((-7105, 2140, 3640), (-4060,
    -1505, -7040),
    (-1160, -7840, 2345)), 4, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0263 : BasePool := (.leaf ⟨((1485, 7470, 3210), (-7830,
    435,
    2610), (2190,
    -3510, 7155)), 0, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0264 : BasePool := (.node gPool6p12_pool12Part0262
    gPool6p12_pool12Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0265 : BasePool := (.leaf ⟨((-2205, 7290, 3210), (4590,
    3885, -5670),
    (-6510, 270, -5085)), 0, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0266 : BasePool := (.leaf ⟨((1725, -2610, -7650), (-4950,
    -6525, 1110),
    (-6390, 4350, -2925)), 0, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0267 : BasePool := (.node gPool6p12_pool12Part0265
    gPool6p12_pool12Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0268 : BasePool := (.node gPool6p12_pool12Part0264
    gPool6p12_pool12Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0269 : BasePool := (.node gPool6p12_pool12Part0261
    gPool6p12_pool12Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0270 : BasePool := (.leaf ⟨((4865, -6580, 1160),
    (140, 1535, 8120), (-6680, -4760, 1015)), 1, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0271 : BasePool := (.leaf ⟨((5345, -3760, 5060), (-6160,
    -1705, 5240), (-1340, -7160, -3905)), 1, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0272 : BasePool := (.node gPool6p12_pool12Part0270
    gPool6p12_pool12Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0273 : BasePool := (.leaf ⟨((1145, -8140, 860),
    (-6940, -505, 4460), (-4340, -1340, -6905)), 1, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0274 : BasePool := (.leaf ⟨((6185, 5480, -160), (1960,
    -1985, 7780), (5120, -5860, -2785)), 1, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0275 : BasePool := (.node gPool6p12_pool12Part0273
    gPool6p12_pool12Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0276 : BasePool := (.node gPool6p12_pool12Part0272
    gPool6p12_pool12Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0277 : BasePool := (.leaf ⟨((7615, 580,
    3160), (1340, 6815, -4480), (-2920, 4640, 6185)), 1, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0278 : BasePool := (.leaf ⟨((-4985, 4780, 4540),
    (5660, 185, 6020), (3380, 6740, -3385)), 1, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0279 : BasePool := (.node gPool6p12_pool12Part0277
    gPool6p12_pool12Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0280 : BasePool := (.leaf ⟨((3455, -6440, 3860),
    (-7160, -4105, -440), (2260, -3160, -7295)), 3, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0281 : BasePool := (.leaf ⟨((5825, 5860, 200), (-860,
    575, 8200), (5800, -5800, 1015)), 3, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0282 : BasePool := (.node gPool6p12_pool12Part0280
    gPool6p12_pool12Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0283 : BasePool := (.node gPool6p12_pool12Part0279
    gPool6p12_pool12Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0284 : BasePool := (.node gPool6p12_pool12Part0276
    gPool6p12_pool12Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0285 : BasePool := (.node gPool6p12_pool12Part0269
    gPool6p12_pool12Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0286 : BasePool := (.leaf ⟨((8225,
    -800, -140), (-800, -7735, -2800), (140, 2800, -7775)), 4, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0287 : BasePool := (.leaf ⟨((-4985, 6380,
    -1660), (-5860, -3335, 4780), (3020, 4060, 6535)), 4, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0288 : BasePool := (.node gPool6p12_pool12Part0286
    gPool6p12_pool12Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0289 : BasePool := (.leaf ⟨((7725, 1890,
    2250), (-162, -6045, 5634), (2934, -5310, -5613)), 0, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0290 : BasePool := (.leaf ⟨((-915, -4410, 6930),
    (5418, -5565, -2826), (6174, 4230, 3507)), 0, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0291 : BasePool := (.node gPool6p12_pool12Part0289
    gPool6p12_pool12Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0292 : BasePool := (.node gPool6p12_pool12Part0288
    gPool6p12_pool12Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0293 : BasePool := (.leaf ⟨((1683,
    -8070, -594), (4806, 1485, -6558), (6510, 990, 4995)), 0, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0294 : BasePool := (.leaf ⟨((6237, 1650,
    -5166), (2466, -7875, 462), (-4830, -1890, -6435)), 0, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0295 : BasePool := (.node gPool6p12_pool12Part0293
    gPool6p12_pool12Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0296 : BasePool := (.leaf ⟨((-3357,
    -5970, 4626), (-6174, 5085, 2082), (-4350, -2610, -6525)), 0, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0297 : BasePool := (.leaf ⟨((-2547,
    -2454, 7470), (-7290, -2205, -3210), (2946, -7578, -1485)), 0, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0298 : BasePool := (.node gPool6p12_pool12Part0296
    gPool6p12_pool12Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0299 : BasePool := (.node gPool6p12_pool12Part0295
    gPool6p12_pool12Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0300 : BasePool := (.node gPool6p12_pool12Part0292
    gPool6p12_pool12Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0301 : BasePool := (.leaf ⟨((4323, 5886, -3870), (-1890,
    -3405, -7290), (-6786, 4698, -435)), 0, 4, 19,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0302 : BasePool := (.leaf ⟨((-3885, -5994, 4158), (5670,
    483, 5994), (-4590, 5670, 3885)), 0, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0303 : BasePool := (.node gPool6p12_pool12Part0301
    gPool6p12_pool12Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0304 : BasePool := (.leaf ⟨((2115, 7290, 3270), (1590,
    -3699, 7218), (7830, -1218, -2349)), 0, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0305 : BasePool := (.leaf ⟨((-2835, 522, 7746), (4890,
    6525,
    1350), (-6030, 5046, -2547)), 0, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0306 : BasePool := (.node gPool6p12_pool12Part0304
    gPool6p12_pool12Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0307 : BasePool := (.node gPool6p12_pool12Part0303
    gPool6p12_pool12Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0308 : BasePool := (.leaf ⟨((-5085, 2610, 5970), (-3690,
    -7395, 90), (5370, -2610, 5715)), 0, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0309 : BasePool := (.leaf ⟨((1485, -3210, 7470), (-2190,
    7155, 3510), (-7830, -2610, 435)), 0, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0310 : BasePool := (.node gPool6p12_pool12Part0308
    gPool6p12_pool12Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0311 : BasePool := (.leaf ⟨((-5085, -270, -6510), (5670,
    3885, -4590), (3210, -7290, -2205)), 0, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0312 : BasePool := (.leaf ⟨((3555, -2610, 6990), (7290,
    -435, -3870), (1590, 7830, 2115)), 0, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0313 : BasePool := (.node gPool6p12_pool12Part0311
    gPool6p12_pool12Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0314 : BasePool := (.node gPool6p12_pool12Part0310
    gPool6p12_pool12Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0315 : BasePool := (.node gPool6p12_pool12Part0307
    gPool6p12_pool12Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0316 : BasePool := (.node gPool6p12_pool12Part0300
    gPool6p12_pool12Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0317 : BasePool := (.node gPool6p12_pool12Part0285
    gPool6p12_pool12Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0318 : BasePool := (.leaf ⟨((-3385, 6020, -4540), (6740,
    185, -4780), (-3380,
    -5660, -4985)), 1, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0319 : BasePool := (.leaf ⟨((1985, -5860, 5480), (7780,
    2785, 160), (-1960, 5120,
    6185)), 1, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0320 : BasePool := (.node gPool6p12_pool12Part0318
    gPool6p12_pool12Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0321 : BasePool := (.leaf ⟨((5575, 6100, -140), (-1700,
    1735, 7900), (5860, -5300,
    2425)), 1, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0322 : BasePool := (.leaf ⟨((-2785, 580, 7760), (-4540,
    -6815, -1120), (6320, -4640,
    2615)), 3, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0323 : BasePool := (.node gPool6p12_pool12Part0321
    gPool6p12_pool12Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0324 : BasePool := (.node gPool6p12_pool12Part0320
    gPool6p12_pool12Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0325 : BasePool := (.leaf ⟨((-6815, -4540, 1120), (580,
    -2785, -7760),
    (4640, -6320, 2615)), 3, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0326 : BasePool := (.leaf ⟨((-185, -7540, -3380), (-1820,
    3335, -7340),
    (8060, 580, -1735)), 3, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0327 : BasePool := (.node gPool6p12_pool12Part0325
    gPool6p12_pool12Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0328 : BasePool := (.leaf ⟨((-3415, 2320, 7160), (-2960,
    6815, -3620),
    (-6920, -4060, -1985)), 3, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0329 : BasePool := (.leaf ⟨((5335, 5960, 2080), (6280,
    -4735, -2540),
    (-640, 3220, -7585)), 3, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0330 : BasePool := (.node gPool6p12_pool12Part0328
    gPool6p12_pool12Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0331 : BasePool := (.node gPool6p12_pool12Part0327
    gPool6p12_pool12Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0332 : BasePool := (.node gPool6p12_pool12Part0324
    gPool6p12_pool12Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0333 : BasePool := (.leaf ⟨((-2135, 1880, -7760),
    (7640, 2815, -1420), (2320, -7540, -2465)), 3, 0, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0334 : BasePool := (.leaf ⟨((-505, 8140, -1340),
    (-6940, -1145, -4340), (-4460, 860, 6905)), 4, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0335 : BasePool := (.node gPool6p12_pool12Part0333
    gPool6p12_pool12Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0336 : BasePool := (.leaf ⟨((4985, 5860, -3020),
    (-6380, 3335, -4060), (-1660, 4780, 6535)), 4, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0337 : BasePool := (.leaf ⟨((-7255, 3760, 1240),
    (3440, 4705, 5860), (1960, 5660, -5695)), 4, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0338 : BasePool := (.node gPool6p12_pool12Part0336
    gPool6p12_pool12Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0339 : BasePool := (.node gPool6p12_pool12Part0335
    gPool6p12_pool12Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0340 : BasePool := (.leaf ⟨((2349,
    -2610, 7482), (-4830, 5715, 3510), (-6282, -5370, 99)), 0, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0341 : BasePool := (.leaf ⟨((1245, -6210,
    5310), (3618, 5235, 5274), (-7326, 1530, 3507)), 0, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0342 : BasePool := (.node gPool6p12_pool12Part0340
    gPool6p12_pool12Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0343 : BasePool := (.leaf ⟨((-483, 5670,
    -5994), (5994, -3885, -4158), (-5670, -4590, -3885)), 0, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0344 : BasePool := (.leaf ⟨((7155, 3510,
    2190), (-1002, 5715, -5886), (-4014, 4830, 5373)), 0, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0345 : BasePool := (.node gPool6p12_pool12Part0343
    gPool6p12_pool12Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0346 : BasePool := (.node gPool6p12_pool12Part0342
    gPool6p12_pool12Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0347 : BasePool := (.node gPool6p12_pool12Part0339
    gPool6p12_pool12Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0348 : BasePool := (.node gPool6p12_pool12Part0332
    gPool6p12_pool12Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0349 : BasePool := (.leaf ⟨((-3507, 6930, -2826), (6174,
    915, -5418), (-4230, -4410, -5565)), 0, 2, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0350 : BasePool := (.leaf ⟨((3885, 7290, -270), (1782,
    -1245, -7974), (-7074, 3690, -2157)), 0, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0351 : BasePool := (.node gPool6p12_pool12Part0349
    gPool6p12_pool12Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0352 : BasePool := (.leaf ⟨((-2925, 6390, -4350), (3702,
    -2925, -6786), (-6786, -4350, -1827)), 0, 3, 5,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0353 : BasePool := (.leaf ⟨((-4077, 6930, -1914), (-5214,
    -4365, -4698), (-4950, -1110, 6525)), 0, 3, 11,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0354 : BasePool := (.node gPool6p12_pool12Part0352
    gPool6p12_pool12Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0355 : BasePool := (.node gPool6p12_pool12Part0351
    gPool6p12_pool12Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0356 : BasePool := (.leaf ⟨((3885, 4590, 5670), (-4158,
    -3885, 5994), (5994, -5670, 483)), 0,
    3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0357 : BasePool := (.leaf ⟨((-861, -702, -8190), (702,
    -8211, 630), (-8190, -630, 915)), 0, 4, 10,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0358 : BasePool := (.node gPool6p12_pool12Part0356
    gPool6p12_pool12Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0359 : BasePool := (.leaf ⟨((5571, 4722, -3870), (-1278,
    -4221, -6990), (-5970, 5310, -2115)), 0, 4,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0360 : BasePool := (.leaf ⟨((2115, -5970, 5310), (-7794,
    -333, 2730), (-1758, -5706, -5715)), 0, 4, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0361 : BasePool := (.node gPool6p12_pool12Part0359
    gPool6p12_pool12Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0362 : BasePool := (.node gPool6p12_pool12Part0358
    gPool6p12_pool12Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0363 : BasePool := (.node gPool6p12_pool12Part0355
    gPool6p12_pool12Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0364 : BasePool := (.leaf ⟨((333, -7794, -2730), (-5970,
    -2115, 5310), (-5706, 1758,
    -5715)), 0, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0365 : BasePool := (.leaf ⟨((-1731, 4158, 6930), (-4158,
    5619, -4410), (-6930, -4410,
    915)), 0, 4, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0366 : BasePool := (.node gPool6p12_pool12Part0364
    gPool6p12_pool12Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0367 : BasePool := (.leaf ⟨((4365, -4698, 5214), (1110,
    6525, 4950), (-6930, -1914,
    4077)), 0, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0368 : BasePool := (.leaf ⟨((1485, -7830, 2190), (7050,
    2349, 3618), (-4050, 1218, 7101)),
    0, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0369 : BasePool := (.node gPool6p12_pool12Part0367
    gPool6p12_pool12Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0370 : BasePool := (.node gPool6p12_pool12Part0366
    gPool6p12_pool12Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0371 : BasePool := (.leaf ⟨((7423, 2920, 2164), (2360,
    -7615, 2180), (2764, -1340,
    -7673)), 1, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0372 : BasePool := (.leaf ⟨((7105, 4060, -1160), (-4196,
    6535, -2828), (-472, 3020,
    7679)), 1, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0373 : BasePool := (.node gPool6p12_pool12Part0371
    gPool6p12_pool12Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0374 : BasePool := (.leaf ⟨((-1537, -7540, -3016), (7540,
    -185, -3380), (3016,
    -3380, 6913)), 1, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0375 : BasePool := (.leaf ⟨((-2311, 7580, 2348), (1348,
    2785, -7664), (-7820,
    -1760, -2015)), 1, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0376 : BasePool := (.node gPool6p12_pool12Part0374
    gPool6p12_pool12Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0377 : BasePool := (.node gPool6p12_pool12Part0373
    gPool6p12_pool12Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0378 : BasePool := (.node gPool6p12_pool12Part0370
    gPool6p12_pool12Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0379 : BasePool := (.node gPool6p12_pool12Part0363
    gPool6p12_pool12Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0380 : BasePool := (.node gPool6p12_pool12Part0348
    gPool6p12_pool12Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0381 : BasePool := (.node gPool6p12_pool12Part0317
    gPool6p12_pool12Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0382 : BasePool := (.leaf ⟨((-4345, -5740, -4060),
    (-7028,
    3679, 2320), (196, 4672, -6815)), 1, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0383 : BasePool := (.leaf ⟨((65,
    -3640, -7420), (-6440, -4673, 2236), (-5180, 5764, -2873)), 1, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0384 : BasePool := (.node gPool6p12_pool12Part0382
    gPool6p12_pool12Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0385 : BasePool := (.leaf ⟨((-2345, 3448, -7136), (-1160,
    -7511, -3248), (-7840, 80, 2615)), 1, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0386 : BasePool := (.leaf ⟨((-6185, 3160, 4480), (-1960,
    5033, -6256), (-5120, -5744, -3017)), 1, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0387 : BasePool := (.node gPool6p12_pool12Part0385
    gPool6p12_pool12Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0388 : BasePool := (.node gPool6p12_pool12Part0384
    gPool6p12_pool12Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0389 : BasePool := (.leaf ⟨((2465, -2320, -7540), (6880,
    -3233, 3244), (-3860, -7244, 967)), 1, 6, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0390 : BasePool := (.leaf ⟨((6559, 4100, -2912), (3812,
    -7175, -1516), (-3280, -140, -7585)), 3, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0391 : BasePool := (.node gPool6p12_pool12Part0389
    gPool6p12_pool12Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0392 : BasePool := (.leaf ⟨((-5641, 2920, 5288), (1688,
    -6185, 5216), (5800, 4640, 3625)), 3, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0393 : BasePool := (.leaf ⟨((-319, 2020, -8008), (-1508,
    7865, 2044), (8120, 1540, 65)), 3, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0394 : BasePool := (.node gPool6p12_pool12Part0392
    gPool6p12_pool12Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0395 : BasePool := (.node gPool6p12_pool12Part0391
    gPool6p12_pool12Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0396 : BasePool := (.node gPool6p12_pool12Part0388
    gPool6p12_pool12Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0397 : BasePool := (.leaf ⟨((-6625, -3536, 3452), (4640,
    -2465, 6380), (-1700, 7052, 3961)), 3, 5,
    6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0398 : BasePool := (.leaf ⟨((-4417, -4100, 5656), (5380,
    -6265, -340), (4456, 3500, 6017)), 4, 3, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0399 : BasePool := (.node gPool6p12_pool12Part0397
    gPool6p12_pool12Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0400 : BasePool := (.leaf ⟨((2593, -5824, -5260), (7024,
    4193, -1180), (3500, -4100, 6265)), 4, 4,
    1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0401 : BasePool := (.leaf ⟨((-1799, -868, -8020), (-7780,
    -1985, 1960), (-2132, 7976, -385)), 4, 4, 2,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0402 : BasePool := (.node gPool6p12_pool12Part0400
    gPool6p12_pool12Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0403 : BasePool := (.node gPool6p12_pool12Part0399
    gPool6p12_pool12Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0404 : BasePool := (.leaf ⟨((4345, -4060, -5740), (6692,
    319, 4840), (-2156, -7192, 3455)),
    4, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0405 : BasePool := (.leaf ⟨((-7967, -1744, 1340), (1856,
    -8033, 580), (1180, 860, 8135)), 4, 4, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0406 : BasePool := (.node gPool6p12_pool12Part0404
    gPool6p12_pool12Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0407 : BasePool := (.leaf ⟨((-3905, -7192, -1156), (7160,
    -4031, 892), (-1340, -580, 8135)), 4, 5, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0408 : BasePool := (.leaf ⟨((1735, -6100, 5300), (7340,
    3457, 1576), (-3380, 4376, 6143)), 4, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0409 : BasePool := (.node gPool6p12_pool12Part0407
    gPool6p12_pool12Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0410 : BasePool := (.node gPool6p12_pool12Part0406
    gPool6p12_pool12Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0411 : BasePool := (.node gPool6p12_pool12Part0403
    gPool6p12_pool12Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0412 : BasePool := (.node gPool6p12_pool12Part0396
    gPool6p12_pool12Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0413 : BasePool := (.leaf ⟨((2425, 4628, 6404), (-5300,
    5921, -2272), (-5860, -3440,
    4705)), 4, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0414 : BasePool := (.leaf ⟨((1415, 4708, -6644), (-220,
    -6719, -4808), (-8140, 1000,
    -1025)), 4, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0415 : BasePool := (.node gPool6p12_pool12Part0413
    gPool6p12_pool12Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0416 : BasePool := (.leaf ⟨((2755, -1102, 7714), (5510,
    6061, -1102), (-5510,
    5510, 2755)), 3, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0417 : BasePool := (.leaf ⟨((-5985, 4560, -3420), (0,
    -4959,
    -6612), (-5700, -4788,
    3591)), 0, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0418 : BasePool := (.node gPool6p12_pool12Part0416
    gPool6p12_pool12Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0419 : BasePool := (.node gPool6p12_pool12Part0415
    gPool6p12_pool12Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0420 : BasePool := (.leaf ⟨((5985, 0, 5700), (-4560,
    -4959,
    4788), (3420,
    -6612, -3591)), 0, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0421 : BasePool := (.leaf ⟨((6061, -3230, -4598), (1102,
    7315, -3686), (5510, 2090,
    5795)), 1, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0422 : BasePool := (.node gPool6p12_pool12Part0420
    gPool6p12_pool12Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0423 : BasePool := (.leaf ⟨((-6003, 4350, -3654), (1854,
    6525, 4722), (5370, 2610,
    -5715)), 0, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0424 : BasePool := (.leaf ⟨((-1677, 7470, 3114), (6786,
    -435, 4698), (4410, 3510, -6045)),
    0, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0425 : BasePool := (.node gPool6p12_pool12Part0423
    gPool6p12_pool12Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0426 : BasePool := (.node gPool6p12_pool12Part0422
    gPool6p12_pool12Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0427 : BasePool := (.node gPool6p12_pool12Part0419
    gPool6p12_pool12Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0428 : BasePool := (.leaf ⟨((-4365, -1110, -6930), (4698,
    -6525, -1914),
    (-5214, -4950, 4077)), 0, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0429 : BasePool := (.leaf ⟨((-2835, 522, -7746), (4890,
    6525, -1350), (6030,
    -5046, -2547)), 0, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0430 : BasePool := (.node gPool6p12_pool12Part0428
    gPool6p12_pool12Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0431 : BasePool := (.leaf ⟨((-2041, -6700, 4388), (-7988,
    1375, -1616),
    (580, -4640, -6815)), 1, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0432 : BasePool := (.leaf ⟨((4255, -7076, -368), (-5060,
    -3335, 5620),
    (-4960, -2668, -6049)), 1, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0433 : BasePool := (.node gPool6p12_pool12Part0431
    gPool6p12_pool12Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0434 : BasePool := (.node gPool6p12_pool12Part0430
    gPool6p12_pool12Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0435 : BasePool := (.leaf ⟨((-4103, -6796, 2300), (5996,
    -4703, -3200), (3940, 80, 7265)), 4, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0436 : BasePool := (.leaf ⟨((-3335, 6380, -4060), (1460,
    4897,
    6496), (7420, 1904, -3103)), 4, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0437 : BasePool := (.node gPool6p12_pool12Part0435
    gPool6p12_pool12Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0438 : BasePool := (.leaf ⟨((2465, 2320, 7540), (4640,
    -6815,
    580), (6380, 4060, -3335)), 4, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0439 : BasePool := (.leaf ⟨((-6525, -2610, -4350), (-522,
    7395, -3654),
    (5046, -2610, -6003)), 0, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0440 : BasePool := (.node gPool6p12_pool12Part0438
    gPool6p12_pool12Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0441 : BasePool := (.node gPool6p12_pool12Part0437
    gPool6p12_pool12Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0442 : BasePool := (.node gPool6p12_pool12Part0434
    gPool6p12_pool12Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0443 : BasePool := (.node gPool6p12_pool12Part0427
    gPool6p12_pool12Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0444 : BasePool := (.node gPool6p12_pool12Part0412
    gPool6p12_pool12Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0445 : BasePool := (.leaf ⟨((-3135,
    -6840, -3420), (-6840, 855, 4560), (-3420, 4560, -5985)), 0, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0446 : BasePool := (.leaf ⟨((-2465,
    -4640, -6380), (4640, 4553, -5104), (6380, -5104, 1247)), 1, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0447 : BasePool := (.node gPool6p12_pool12Part0445
    gPool6p12_pool12Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0448 : BasePool := (.leaf ⟨((-3335, -4060, 6380), (6380,
    2233, 4756), (-4060, 6844, 2233)), 4, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0449 : BasePool := (.leaf ⟨((7277, -190, 3914), (-1330,
    -7885, 2090), (3686, -2470, -6973)), 1, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0450 : BasePool := (.node gPool6p12_pool12Part0448
    gPool6p12_pool12Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0451 : BasePool := (.node gPool6p12_pool12Part0447
    gPool6p12_pool12Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0452 : BasePool := (.leaf ⟨((-385, -6380, -5240), (-7060,
    -2465, 3520), (-4280, 4640, -5335)), 4, 0, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0453 : BasePool := (.leaf ⟨((-1985, -7160, -3620),
    (-6920,
    3415, -2960), (4060, 2320, -6815)), 1, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0454 : BasePool := (.node gPool6p12_pool12Part0452
    gPool6p12_pool12Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0455 : BasePool := (.leaf ⟨((1827, -6990, 4014), (-6786,
    -3555, -3102), (4350, -2610, -6525)), 0, 3, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0456 : BasePool := (.leaf ⟨((-7395, -90, -3690), (-3654,
    1347, 7290), (522, 8154, -1245)), 0, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0457 : BasePool := (.node gPool6p12_pool12Part0455
    gPool6p12_pool12Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0458 : BasePool := (.node gPool6p12_pool12Part0454
    gPool6p12_pool12Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0459 : BasePool := (.node gPool6p12_pool12Part0451
    gPool6p12_pool12Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0460 : BasePool := (.leaf ⟨((319, -6692, 4840), (4060,
    4345,
    5740), (-7192, 2156, 3455)), 1,
    4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0461 : BasePool := (.leaf ⟨((-2615, 1120, -7760), (7840,
    457, -2576), (80, -8176, -1207)), 1, 6, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0462 : BasePool := (.node gPool6p12_pool12Part0460
    gPool6p12_pool12Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0463 : BasePool := (.leaf ⟨((2755, 7714, -1102), (-5510,
    2755, 5510), (5510, -1102, 6061)), 2, 6, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0464 : BasePool := (.leaf ⟨((-7353, -3420, -1596),
    (-1596,
    5985, -5472), (3420, -4560, -5985)), 0, 3, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0465 : BasePool := (.node gPool6p12_pool12Part0463
    gPool6p12_pool12Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0466 : BasePool := (.node gPool6p12_pool12Part0462
    gPool6p12_pool12Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0467 : BasePool := (.leaf ⟨((-3325, -5890, 4750), (3610,
    3325, 6650), (-6650, 4750, 1235)),
    2, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0468 : BasePool := (.leaf ⟨((-5795, -190, -5890), (5510,
    2755, -5510), (2090, -7790, -1805)), 4, 0,
    0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0469 : BasePool := (.node gPool6p12_pool12Part0467
    gPool6p12_pool12Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0470 : BasePool := (.leaf ⟨((6525, 4350, -2610), (1110,
    2925, 7650), (4950, -6390, 1725)), 0, 0,
    20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0471 : BasePool := (.leaf ⟨((1725, 4950, 6390), (-2610,
    6525, -4350), (-7650, -1110, 2925)), 0, 0, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0472 : BasePool := (.node gPool6p12_pool12Part0470
    gPool6p12_pool12Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0473 : BasePool := (.node gPool6p12_pool12Part0469
    gPool6p12_pool12Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0474 : BasePool := (.node gPool6p12_pool12Part0466
    gPool6p12_pool12Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0475 : BasePool := (.node gPool6p12_pool12Part0459
    gPool6p12_pool12Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0476 : BasePool := (.leaf ⟨((5235, -3618, 5274), (-6210,
    -1245, 5310),
    (-1530, -7326, -3507)), 0, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0477 : BasePool := (.leaf ⟨((2835, 4890, 6030), (-7290,
    -531, 3858), (2670,
    -6642, 4131)), 0, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0478 : BasePool := (.node gPool6p12_pool12Part0476
    gPool6p12_pool12Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0479 : BasePool := (.leaf ⟨((6525, 2610, 4350), (1350,
    -7725, 2610), (4890,
    -1350, -6525)), 0, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0480 : BasePool := (.leaf ⟨((-6215, -5060, 2020), (4820,
    -6535, -1540), (2540, 20,
    7865)), 1, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0481 : BasePool := (.node gPool6p12_pool12Part0479
    gPool6p12_pool12Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0482 : BasePool := (.node gPool6p12_pool12Part0478
    gPool6p12_pool12Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0483 : BasePool := (.leaf ⟨((-4295, 7060, -140), (5860,
    3655, 4540), (3940,
    2260, -6905)), 1, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0484 : BasePool := (.leaf ⟨((2975, -7360, 2300), (7360,
    1975, -3200), (2300, 3200,
    7265)), 1, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0485 : BasePool := (.node gPool6p12_pool12Part0483
    gPool6p12_pool12Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0486 : BasePool := (.leaf ⟨((-7105, -4060, -1160),
    (-2140,
    1505, 7840), (-3640,
    7040, -2345)), 2, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0487 : BasePool := (.leaf ⟨((-4985, 3380, -5660), (4540,
    -3385, -6020), (-4780,
    -6740, 185)), 3, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0488 : BasePool := (.node gPool6p12_pool12Part0486
    gPool6p12_pool12Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0489 : BasePool := (.node gPool6p12_pool12Part0485
    gPool6p12_pool12Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0490 : BasePool := (.node gPool6p12_pool12Part0482
    gPool6p12_pool12Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0491 : BasePool := (.leaf ⟨((-6815, -2320, -4060), (3760,
    -6985, -2320), (-2780, -3760, 6815)), 4, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0492 : BasePool := (.leaf ⟨((-7615, -1340, 2920), (580,
    6815,
    4640), (-3160, 4480, -6185)), 4, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0493 : BasePool := (.node gPool6p12_pool12Part0491
    gPool6p12_pool12Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0494 : BasePool := (.leaf ⟨((-3507, -6930, 2826), (-6174,
    915, -5418), (4230, -4410, -5565)), 0, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0495 : BasePool := (.leaf ⟨((-4563, 3270, -6066), (6534,
    4365,
    -2562), (2190, -6210, -4995)), 0, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0496 : BasePool := (.node gPool6p12_pool12Part0494
    gPool6p12_pool12Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0497 : BasePool := (.node gPool6p12_pool12Part0493
    gPool6p12_pool12Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0498 : BasePool := (.leaf ⟨((7725, 2250, 1890),
    (-666, -3837, 7290), (2862, -6966, -3405)), 0, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0499 : BasePool := (.leaf ⟨((45, 8190, -1110), (-2946,
    1053, 7650), (7722, 354, 2925)), 0, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0500 : BasePool := (.node gPool6p12_pool12Part0498
    gPool6p12_pool12Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0501 : BasePool := (.leaf ⟨((3123, -7314, 2250), (-7650,
    -2925, 1110), (-186, -2502, -7875)), 0, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0502 : BasePool := (.leaf ⟨((7725, 1350, 2610), (-2646,
    3,
    7830), (1278, -8154, 435)), 0, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0503 : BasePool := (.node gPool6p12_pool12Part0501
    gPool6p12_pool12Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0504 : BasePool := (.node gPool6p12_pool12Part0500
    gPool6p12_pool12Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0505 : BasePool := (.node gPool6p12_pool12Part0497
    gPool6p12_pool12Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0506 : BasePool := (.node gPool6p12_pool12Part0490
    gPool6p12_pool12Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0507 : BasePool := (.node gPool6p12_pool12Part0475
    gPool6p12_pool12Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0508 : BasePool := (.node gPool6p12_pool12Part0444
    gPool6p12_pool12Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0509 : BasePool := (.node gPool6p12_pool12Part0381
    gPool6p12_pool12Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12Part0510 : BasePool := (.node gPool6p12_pool12Part0254
    gPool6p12_pool12Part0509)

/-- Generated certificate root. -/
noncomputable def pool12 : BasePool := gPool6p12_pool12Part0510

theorem pool12_ok : poolValid 19 29 dirs19 dirs29 pool12 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
