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
noncomputable abbrev gPool6p12_pool12_part_0000 : BasePool := (.leaf ⟨((5695, 5704, 1828), (-1240,
    -1345, 8060), (5860, -5828, -71)), 1, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0001 : BasePool := (.leaf ⟨((-385, -5240, 6380), (8216,
    385,
    812), (-812, 6380, 5191)), 3, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0002 : BasePool := (.node gPool6p12_pool12_part_0000
    gPool6p12_pool12_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0003 : BasePool := (.leaf ⟨((1865, -3440, 7280), (7280,
    3913,
    -16), (-3440, 6416, 3913)), 3, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0004 : BasePool := (.leaf ⟨((7295, 2824, -2668), (-3160,
    7615, -580),
    (2260, 1532, 7801)), 3, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0005 : BasePool := (.node gPool6p12_pool12_part_0003
    gPool6p12_pool12_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0006 : BasePool := (.node gPool6p12_pool12_part_0002
    gPool6p12_pool12_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0007 : BasePool := (.leaf ⟨((-2495, -7672, -1796),
    (-6440,
    3071, -4172), (4540, 140, -6905)), 3, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0008 : BasePool := (.leaf ⟨((5575, -4876, -3668), (140,
    -4865,
    6680), (-6100, -4568, -3199)), 3, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0009 : BasePool := (.node gPool6p12_pool12_part_0007
    gPool6p12_pool12_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0010 : BasePool := (.leaf ⟨((-265, -5720, 5960), (1000,
    5897, 5704), (-8200, 904, 503)), 3, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0011 : BasePool := (.leaf ⟨((5695, 4508, -3944), (-5660,
    5831,
    -1508), (1960, 3740, 7105)), 3, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0012 : BasePool := (.node gPool6p12_pool12_part_0010
    gPool6p12_pool12_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0013 : BasePool := (.node gPool6p12_pool12_part_0009
    gPool6p12_pool12_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0014 : BasePool := (.node gPool6p12_pool12_part_0006
    gPool6p12_pool12_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0015 : BasePool := (.leaf ⟨((4105, 440, 7160),
    (-3256, 7465, 1408), (-6392, -3520, 3881)), 4, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0016 : BasePool := (.leaf ⟨((511, 4280, 7052), (-8248,
    385, 364), (-140, -7060, 4295)), 4, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0017 : BasePool := (.node gPool6p12_pool12_part_0015
    gPool6p12_pool12_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0018 : BasePool := (.leaf ⟨((1705, -3760, 7160), (-496,
    7255, 3928), (-8072, -1240, 1271)), 4, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0019 : BasePool := (.leaf ⟨((7097, -4196, 580), (3196,
    6047,
    4640), (-2780, -3760, 6815)), 4, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0020 : BasePool := (.node gPool6p12_pool12_part_0018
    gPool6p12_pool12_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0021 : BasePool := (.node gPool6p12_pool12_part_0017
    gPool6p12_pool12_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0022 : BasePool := (.leaf ⟨((-7775, 1568, 2324),
    (-2800, -4001, -6668), (-140, -7060, 4295)), 4, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0023 : BasePool := (.leaf ⟨((-7615, 2920, -1340),
    (-2360, -7423, -2764), (-2180, -2164, 7673)), 4, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0024 : BasePool := (.node gPool6p12_pool12_part_0022
    gPool6p12_pool12_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0025 : BasePool := (.leaf ⟨((1865, -1616,
    7888), (3760, -6985, -2320), (7120, 4112, -841)), 4, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0026 : BasePool := (.leaf ⟨((-3745, 4144, -6092),
    (-640, 6625, 4900), (7340, 2692, -2681)), 4, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0027 : BasePool := (.node gPool6p12_pool12_part_0025
    gPool6p12_pool12_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0028 : BasePool := (.node gPool6p12_pool12_part_0024
    gPool6p12_pool12_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0029 : BasePool := (.node gPool6p12_pool12_part_0021
    gPool6p12_pool12_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0030 : BasePool := (.node gPool6p12_pool12_part_0014
    gPool6p12_pool12_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0031 : BasePool := (.leaf ⟨((4105, -5464, -4648), (3160,
    6185, -4480), (6440, 448, 5161)), 4, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0032 : BasePool := (.leaf ⟨((-7265, 2300, 3200), (3940,
    4103, 5996), (80, 6796, -4703)), 4, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0033 : BasePool := (.node gPool6p12_pool12_part_0031
    gPool6p12_pool12_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0034 : BasePool := (.leaf ⟨((-2465, 116, -7888), (-7060,
    3655, 2260), (3520, 7412, -991)), 4, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0035 : BasePool := (.leaf ⟨((-3135, 6840, -3420), (6840,
    855, -4560), (-3420, -4560, -5985)), 0, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0036 : BasePool := (.node gPool6p12_pool12_part_0034
    gPool6p12_pool12_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0037 : BasePool := (.node gPool6p12_pool12_part_0033
    gPool6p12_pool12_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0038 : BasePool := (.leaf ⟨((7885, -1330, 2090), (2090,
    7315, -3230), (-1330, 3610, 7315)), 4, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0039 : BasePool := (.leaf ⟨((3625, 5800, -4640), (-5800,
    -1015, -5800), (-4640, 5800, 3625)), 1, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0040 : BasePool := (.node gPool6p12_pool12_part_0038
    gPool6p12_pool12_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0041 : BasePool := (.leaf ⟨((1235, 4750, -6650), (6650,
    3325, 3610), (4750, -5890, -3325)), 4, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0042 : BasePool := (.leaf ⟨((3103, 4060, 6496), (4060,
    -6815, 2320), (6496, 2320, -4553)), 1, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0043 : BasePool := (.node gPool6p12_pool12_part_0041
    gPool6p12_pool12_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0044 : BasePool := (.node gPool6p12_pool12_part_0040
    gPool6p12_pool12_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0045 : BasePool := (.node gPool6p12_pool12_part_0037
    gPool6p12_pool12_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0046 : BasePool := (.leaf ⟨((-2465, 6380, -4640), (-6380,
    1247, 5104), (4640, 5104, 4553)), 3, 6,
    9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0047 : BasePool := (.leaf ⟨((-1235, -8170, -190), (-6650,
    893, 4826), (-4750, 874, -6707)), 4, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0048 : BasePool := (.node gPool6p12_pool12_part_0046
    gPool6p12_pool12_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0049 : BasePool := (.leaf ⟨((1725, -7650, -2610), (-6390,
    -2925, 4350), (-4950, 1110, -6525)), 0, 0, 10,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0050 : BasePool := (.leaf ⟨((5985, -4560, 3420), (5472,
    5985, -1596), (-1596, 3420, 7353)), 0, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0051 : BasePool := (.node gPool6p12_pool12_part_0049
    gPool6p12_pool12_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0052 : BasePool := (.node gPool6p12_pool12_part_0048
    gPool6p12_pool12_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0053 : BasePool := (.leaf ⟨((265, 4120, -7160), (5960,
    4865,
    3020), (5720, -5260, -2815)), 1, 0,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0054 : BasePool := (.leaf ⟨((-1235, -190, 8170), (-4750,
    -6707, -874), (6650, -4826, 893)), 3, 6, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0055 : BasePool := (.node gPool6p12_pool12_part_0053
    gPool6p12_pool12_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0056 : BasePool := (.leaf ⟨((2547, 6030, -5046), (7746,
    -2835, 522), (-1350, -4890, -6525)), 0, 3,
    13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0057 : BasePool := (.leaf ⟨((-435, -7290, -3870), (2610,
    3555, -6990), (7830, -1590, 2115)), 0, 0, 9,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0058 : BasePool := (.node gPool6p12_pool12_part_0056
    gPool6p12_pool12_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0059 : BasePool := (.node gPool6p12_pool12_part_0055
    gPool6p12_pool12_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0060 : BasePool := (.node gPool6p12_pool12_part_0052
    gPool6p12_pool12_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0061 : BasePool := (.node gPool6p12_pool12_part_0045
    gPool6p12_pool12_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0062 : BasePool := (.node gPool6p12_pool12_part_0030
    gPool6p12_pool12_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0063 : BasePool := (.leaf ⟨((-3385, -7540, 20), (7420,
    -3335,
    -1460), (1340, -580, 8135)), 1, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0064 : BasePool := (.leaf ⟨((-2135, -6160, -5080), (4720,
    -5215, 4340),
    (-6440, -1780, 4865)), 4, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0065 : BasePool := (.node gPool6p12_pool12_part_0063
    gPool6p12_pool12_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0066 : BasePool := (.leaf ⟨((2115, 7290, -3270), (7962,
    -2205, 234),
    (-666, -3210, -7587)), 0, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0067 : BasePool := (.leaf ⟨((-3459, -2610, -7038),
    (-7470,
    435, 3510),
    (-738, 7830, -2541)), 0, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0068 : BasePool := (.node gPool6p12_pool12_part_0066
    gPool6p12_pool12_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0069 : BasePool := (.node gPool6p12_pool12_part_0065
    gPool6p12_pool12_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0070 : BasePool := (.leaf ⟨((435, 3870, -7290), (6786,
    -4323,
    -1890), (-4698, -5886, -3405)), 0, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0071 : BasePool := (.leaf ⟨((-2835, -6510, 4230), (-1890,
    -3789,
    -7098), (7530, -3402, -189)), 0, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0072 : BasePool := (.node gPool6p12_pool12_part_0070
    gPool6p12_pool12_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0073 : BasePool := (.leaf ⟨((385, 7060, -4280), (-364,
    4295,
    7052), (8248, -140, 511)), 1, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0074 : BasePool := (.leaf ⟨((-575, -7640, 3100), (-7736,
    -575, -2852),
    (2852, -3100, -7111)), 1, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0075 : BasePool := (.node gPool6p12_pool12_part_0073
    gPool6p12_pool12_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0076 : BasePool := (.node gPool6p12_pool12_part_0072
    gPool6p12_pool12_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0077 : BasePool := (.node gPool6p12_pool12_part_0069
    gPool6p12_pool12_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0078 : BasePool := (.leaf ⟨((-3071, -6440, -4172),
    (-7672, 2495, 1796), (-140, 4540, -6905)), 1, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0079 : BasePool := (.leaf ⟨((-6535, -3020, 4060),
    (-2828, 7679, 1160), (-4196, -472, -7105)), 4, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0080 : BasePool := (.node gPool6p12_pool12_part_0078
    gPool6p12_pool12_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0081 : BasePool := (.leaf ⟨((-2785, -7760, 580),
    (-160, 673, 8236), (-7780, 2764, -377)), 4, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0082 : BasePool := (.leaf ⟨((-7745, 1028, 2696), (1660,
    -4729, 6572), (2360, 6700, 4225)), 4, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0083 : BasePool := (.node gPool6p12_pool12_part_0081
    gPool6p12_pool12_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0084 : BasePool := (.node gPool6p12_pool12_part_0080
    gPool6p12_pool12_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0085 : BasePool := (.leaf ⟨((2495, 7876, 232),
    (5060, -1415, -6380), (-6040, 2068, -5249)), 4, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0086 : BasePool := (.leaf ⟨((2717, -4750, 6194),
    (7790, 1235, -2470), (494, 6650, 4883)), 1, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0087 : BasePool := (.node gPool6p12_pool12_part_0085
    gPool6p12_pool12_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0088 : BasePool := (.leaf ⟨((5565, 4410, -4230),
    (990, 4995, 6510), (6030, -4890, 2835)), 0, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0089 : BasePool := (.leaf ⟨((5453, -5054, 3610), (5054,
    6403, 1330), (-3610, 1330, 7315)), 4, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0090 : BasePool := (.node gPool6p12_pool12_part_0088
    gPool6p12_pool12_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0091 : BasePool := (.node gPool6p12_pool12_part_0087
    gPool6p12_pool12_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0092 : BasePool := (.node gPool6p12_pool12_part_0084
    gPool6p12_pool12_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0093 : BasePool := (.node gPool6p12_pool12_part_0077
    gPool6p12_pool12_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0094 : BasePool := (.leaf ⟨((185, -6020, 5660), (-6740,
    -3385, -3380), (4780, -4540, -4985)), 3, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0095 : BasePool := (.leaf ⟨((3625, -1000, -7360), (-5800,
    4735, -3500), (4640, 6700, 1375)), 4, 0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0096 : BasePool := (.node gPool6p12_pool12_part_0094
    gPool6p12_pool12_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0097 : BasePool := (.leaf ⟨((435, 3870, 7290), (-2610,
    -6861, 3798), (7830, -2502, 861)), 0, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0098 : BasePool := (.leaf ⟨((-2785, 7760, -580), (6320,
    2615, 4640), (4540, 1120, -6815)), 1, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0099 : BasePool := (.node gPool6p12_pool12_part_0097
    gPool6p12_pool12_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0100 : BasePool := (.node gPool6p12_pool12_part_0096
    gPool6p12_pool12_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0101 : BasePool := (.leaf ⟨((7677, -1386, 2730), (-2730,
    -6435, 4410), (1386, -4998, -6435)), 0, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0102 : BasePool := (.leaf ⟨((-5715, -5970, 90), (-5310,
    5139, 3702), (-2730, 2502, -7389)), 0, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0103 : BasePool := (.node gPool6p12_pool12_part_0101
    gPool6p12_pool12_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0104 : BasePool := (.leaf ⟨((-2115, 7794, -1758), (5970,
    333, -5706), (-5310, -2730, -5715)), 0, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0105 : BasePool := (.leaf ⟨((435, 7290, -3870), (-7830,
    -861, -2502), (-2610, 3798, 6861)), 0, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0106 : BasePool := (.node gPool6p12_pool12_part_0104
    gPool6p12_pool12_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0107 : BasePool := (.node gPool6p12_pool12_part_0103
    gPool6p12_pool12_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0108 : BasePool := (.node gPool6p12_pool12_part_0100
    gPool6p12_pool12_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0109 : BasePool := (.leaf ⟨((-6215, -2020, -5060), (5380,
    -3487, -5216), (-860, -7216,
    3937)), 3, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0110 : BasePool := (.leaf ⟨((-1975, -3968, -6976), (3200,
    6199, -4432), (7360, -3760, 55)),
    3, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0111 : BasePool := (.node gPool6p12_pool12_part_0109
    gPool6p12_pool12_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0112 : BasePool := (.leaf ⟨((-4103, 2300, -6796), (-3940,
    -7265, -80), (-5996, 3200,
    4703)), 4, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0113 : BasePool := (.leaf ⟨((3625, 4640, -5800), (5536,
    2615, 5552), (4952, -6320, -1961)),
    4, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0114 : BasePool := (.node gPool6p12_pool12_part_0112
    gPool6p12_pool12_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0115 : BasePool := (.node gPool6p12_pool12_part_0111
    gPool6p12_pool12_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0116 : BasePool := (.leaf ⟨((-2135, 6440, -4720), (-7976,
    -1495, 1568), (368, 4960,
    6601)), 4, 3, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0117 : BasePool := (.leaf ⟨((5447, -1196, 6100), (6196,
    1697, -5200), (-500, 8000, 2015)),
    4, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0118 : BasePool := (.node gPool6p12_pool12_part_0116
    gPool6p12_pool12_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0119 : BasePool := (.leaf ⟨((-2825, -6328, -4504),
    (-1400,
    5129, -6328), (7640, -1400,
    -2825)), 4, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0120 : BasePool := (.leaf ⟨((7615, -328, -3196), (-680,
    7871, -2428), (3140, 2500, 7225)),
    4, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0121 : BasePool := (.node gPool6p12_pool12_part_0119
    gPool6p12_pool12_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0122 : BasePool := (.node gPool6p12_pool12_part_0118
    gPool6p12_pool12_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0123 : BasePool := (.node gPool6p12_pool12_part_0115
    gPool6p12_pool12_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0124 : BasePool := (.node gPool6p12_pool12_part_0108
    gPool6p12_pool12_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0125 : BasePool := (.node gPool6p12_pool12_part_0093
    gPool6p12_pool12_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0126 : BasePool := (.node gPool6p12_pool12_part_0062
    gPool6p12_pool12_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0127 : BasePool := (.leaf ⟨((2695, 5204, 5828),
    (-6860, -1375, 4400), (3740, -6272, 3871)), 4, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0128 : BasePool := (.leaf ⟨((2755, -7714, 1102), (5510,
    2755, 5510), (-5510, -1102, 6061)), 3, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0129 : BasePool := (.node gPool6p12_pool12_part_0127
    gPool6p12_pool12_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0130 : BasePool := (.leaf ⟨((435, -2610, -7830), (7830,
    -2349, 1218), (-2610, -7482, 2349)), 0, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0131 : BasePool := (.leaf ⟨((-855, 7752, -2736), (-6840,
    855,
    4560), (4560, 2736, 6327)), 0, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0132 : BasePool := (.node gPool6p12_pool12_part_0130
    gPool6p12_pool12_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0133 : BasePool := (.node gPool6p12_pool12_part_0129
    gPool6p12_pool12_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0134 : BasePool := (.leaf ⟨((-5249, 232, -6380),
    (-5800, -3625, 4640), (-2668, 7424, 2465)), 1, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0135 : BasePool := (.leaf ⟨((1015, 3944, -7192), (-1160,
    -7105, -4060), (-8120, 1508, -319)), 4, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0136 : BasePool := (.node gPool6p12_pool12_part_0134
    gPool6p12_pool12_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0137 : BasePool := (.leaf ⟨((2835, 6510, -4230),
    (-4890, 4995, 4410), (6030, 990, 5565)), 0, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0138 : BasePool := (.leaf ⟨((-3325, -1102, -7486), (4750,
    6061, -3002), (5890, -5510, -1805)), 1, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0139 : BasePool := (.node gPool6p12_pool12_part_0137
    gPool6p12_pool12_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0140 : BasePool := (.node gPool6p12_pool12_part_0136
    gPool6p12_pool12_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0141 : BasePool := (.node gPool6p12_pool12_part_0133
    gPool6p12_pool12_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0142 : BasePool := (.leaf ⟨((3059,
    -7562, 1330), (6650, 3325, 3610), (-3838, -266, 7315)), 4, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0143 : BasePool := (.leaf ⟨((3325, 7562,
    266), (6650, -3059, 3838), (3610, -1330, -7315)), 4, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0144 : BasePool := (.node gPool6p12_pool12_part_0142
    gPool6p12_pool12_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0145 : BasePool := (.leaf ⟨((-1025, 8200,
    -140), (1000, 265, 8200), (8140, 1000, -1025)), 1, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0146 : BasePool := (.leaf ⟨((-3625, -4640, -5800),
    (7360, -1375, -3500), (1000, -6700, 4735)), 3, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0147 : BasePool := (.node gPool6p12_pool12_part_0145
    gPool6p12_pool12_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0148 : BasePool := (.node gPool6p12_pool12_part_0144
    gPool6p12_pool12_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0149 : BasePool := (.leaf ⟨((-1865,
    -3760, 7120), (-7280, -2335, -3140), (3440, -6980, -2785)), 3, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0150 : BasePool := (.leaf ⟨((5975,
    -4400, 3640), (-5200, -2015, 6100), (-2360, -6700, -4225)), 4, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0151 : BasePool := (.node gPool6p12_pool12_part_0149
    gPool6p12_pool12_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0152 : BasePool := (.leaf ⟨((-4579, -4750, -4978),
    (-6878,
    3325, 3154), (190, 5890, -5795)), 1, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0153 : BasePool := (.leaf ⟨((1805, 1406, -7942), (7790,
    1805, 2090), (2090, -7942, -931)), 1, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0154 : BasePool := (.node gPool6p12_pool12_part_0152
    gPool6p12_pool12_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0155 : BasePool := (.node gPool6p12_pool12_part_0151
    gPool6p12_pool12_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0156 : BasePool := (.node gPool6p12_pool12_part_0148
    gPool6p12_pool12_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0157 : BasePool := (.node gPool6p12_pool12_part_0141
    gPool6p12_pool12_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0158 : BasePool := (.leaf ⟨((6265, 3500, -4100), (4100,
    -7175, 140), (-3500, -2140, -7175)),
    3, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0159 : BasePool := (.leaf ⟨((-385, -5240, 6380), (-4280,
    -5335, -4640), (7060, -3520, -2465)), 3,
    0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0160 : BasePool := (.node gPool6p12_pool12_part_0158
    gPool6p12_pool12_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0161 : BasePool := (.leaf ⟨((6147, -2250, -5046), (-2454,
    -7875, 522), (-4950, 1110, -6525)),
    0, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0162 : BasePool := (.leaf ⟨((2465, -5356, 5792), (7540,
    -185, -3380), (2320, 6292, 4831)), 1, 5,
    19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0163 : BasePool := (.node gPool6p12_pool12_part_0161
    gPool6p12_pool12_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0164 : BasePool := (.node gPool6p12_pool12_part_0160
    gPool6p12_pool12_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0165 : BasePool := (.leaf ⟨((-2113, 1660, -7816), (-5060,
    -6535, -20), (-6184, 4780,
    2687)), 3, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0166 : BasePool := (.leaf ⟨((6665, 2008, -4456), (-680,
    -7081, -4208), (-4840, 3760,
    -5545)), 3, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0167 : BasePool := (.node gPool6p12_pool12_part_0165
    gPool6p12_pool12_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0168 : BasePool := (.leaf ⟨((-1505, 7040, -4060), (-6416,
    1505, 4988), (4988,
    4060, 5191)), 4, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0169 : BasePool := (.leaf ⟨((-5249, 4232, -4780), (-5800,
    -575, 5860), (2668, 7076,
    3335)), 4, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0170 : BasePool := (.node gPool6p12_pool12_part_0168
    gPool6p12_pool12_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0171 : BasePool := (.node gPool6p12_pool12_part_0167
    gPool6p12_pool12_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0172 : BasePool := (.node gPool6p12_pool12_part_0164
    gPool6p12_pool12_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0173 : BasePool := (.leaf ⟨((7105, 1160, -4060), (-4168,
    3199,
    -6380), (676, 7532, 3335)), 4, 4, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0174 : BasePool := (.leaf ⟨((-5345, -1792, 6044), (-6160,
    3169, -4508),
    (-1340, -7420, -3385)), 4, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0175 : BasePool := (.node gPool6p12_pool12_part_0173
    gPool6p12_pool12_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0176 : BasePool := (.leaf ⟨((8135, -1340, 580), (-1180,
    -7967,
    -1856), (860, 1744, -8033)), 4, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0177 : BasePool := (.leaf ⟨((-2615, 7136, 3248), (-7840,
    -2345,
    -1160), (-80, -3448, 7511)), 4, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0178 : BasePool := (.node gPool6p12_pool12_part_0176
    gPool6p12_pool12_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0179 : BasePool := (.node gPool6p12_pool12_part_0175
    gPool6p12_pool12_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0180 : BasePool := (.leaf ⟨((-505, -7316, -3812),
    (-4460, 3455, -6040), (6940, 1688, -4159)), 4, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0181 : BasePool := (.leaf ⟨((-4735, -4760, -4820),
    (680, -6185, 5440), (-6740, 2720, 3935)), 4, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0182 : BasePool := (.node gPool6p12_pool12_part_0180
    gPool6p12_pool12_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0183 : BasePool := (.leaf ⟨((-6215, -2020,
    -5060), (-2540, 7865, -20), (4820, 1540, -6535)), 3, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0184 : BasePool := (.leaf ⟨((-435, -7830, -2610),
    (-7830, -435, 2610), (-2610, 2610, -7395)), 0, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0185 : BasePool := (.node gPool6p12_pool12_part_0183
    gPool6p12_pool12_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0186 : BasePool := (.node gPool6p12_pool12_part_0182
    gPool6p12_pool12_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0187 : BasePool := (.node gPool6p12_pool12_part_0179
    gPool6p12_pool12_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0188 : BasePool := (.node gPool6p12_pool12_part_0172
    gPool6p12_pool12_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0189 : BasePool := (.node gPool6p12_pool12_part_0157
    gPool6p12_pool12_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0190 : BasePool := (.leaf ⟨((-1015, -5800, -5800), (5800,
    3625, -4640), (5800, -4640, 3625)), 1, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0191 : BasePool := (.leaf ⟨((-1015, 8120, 1160), (-1160,
    1015, -8120), (-8120, -1160, 1015)), 1, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0192 : BasePool := (.node gPool6p12_pool12_part_0190
    gPool6p12_pool12_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0193 : BasePool := (.leaf ⟨((6815, 4060, -2320), (-580,
    -3335, -7540), (-4640, 6380, -2465)), 3, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0194 : BasePool := (.leaf ⟨((-1805, -5510, 5890), (-7790,
    2755, 190), (-2090, -5510, -5795)), 1, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0195 : BasePool := (.node gPool6p12_pool12_part_0193
    gPool6p12_pool12_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0196 : BasePool := (.node gPool6p12_pool12_part_0192
    gPool6p12_pool12_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0197 : BasePool := (.leaf ⟨((-2349, -1218, 7830), (7482,
    2349, 2610), (-2610, 7830, 435)), 0, 4,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0198 : BasePool := (.leaf ⟨((435, -4698, -6786), (-2610,
    -6525, 4350), (-7830, 1914, -1827)), 0, 6, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0199 : BasePool := (.node gPool6p12_pool12_part_0197
    gPool6p12_pool12_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0200 : BasePool := (.leaf ⟨((435, -7830, 2610), (2610,
    -2349, -7482), (7830, 1218, 2349)), 0, 5, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0201 : BasePool := (.leaf ⟨((2755, 5510, 5510), (-190,
    -5795, 5890), (7790, -2090, -1805)), 4, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0202 : BasePool := (.node gPool6p12_pool12_part_0200
    gPool6p12_pool12_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0203 : BasePool := (.node gPool6p12_pool12_part_0199
    gPool6p12_pool12_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0204 : BasePool := (.node gPool6p12_pool12_part_0196
    gPool6p12_pool12_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0205 : BasePool := (.leaf ⟨((-4031, -580, 7192), (4292,
    -6815, 1856), (5800, 4640, 3625)),
    3, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0206 : BasePool := (.leaf ⟨((-841, 2320, -7888), (7888,
    2465, -116), (2320, -7540, -2465)), 3, 2,
    19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0207 : BasePool := (.node gPool6p12_pool12_part_0205
    gPool6p12_pool12_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0208 : BasePool := (.leaf ⟨((6003, 2610, -5046), (-3654,
    7395, -522), (4350, 2610, 6525)), 0, 2,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0209 : BasePool := (.leaf ⟨((3625, -4640, 5800), (-1856,
    -6815, -4292), (7192, 580, -4031)), 1, 3, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0210 : BasePool := (.node gPool6p12_pool12_part_0208
    gPool6p12_pool12_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0211 : BasePool := (.node gPool6p12_pool12_part_0207
    gPool6p12_pool12_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0212 : BasePool := (.leaf ⟨((-3625, -1856, 7192), (-4640,
    6815, -580), (-5800, -4292,
    -4031)), 4, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0213 : BasePool := (.leaf ⟨((-6525, -5046, -522), (4350,
    -6003, 3654), (-2610, 2610,
    7395)), 0, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0214 : BasePool := (.node gPool6p12_pool12_part_0212
    gPool6p12_pool12_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0215 : BasePool := (.leaf ⟨((-1805, 3002, -7486), (-5510,
    -6061, -1102), (-5890,
    4750, 3325)), 4, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0216 : BasePool := (.leaf ⟨((2115, -7830, 1590), (3870,
    -435, -7290), (6990, 2610,
    3555)), 0, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0217 : BasePool := (.node gPool6p12_pool12_part_0215
    gPool6p12_pool12_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0218 : BasePool := (.node gPool6p12_pool12_part_0214
    gPool6p12_pool12_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0219 : BasePool := (.node gPool6p12_pool12_part_0211
    gPool6p12_pool12_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0220 : BasePool := (.node gPool6p12_pool12_part_0204
    gPool6p12_pool12_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0221 : BasePool := (.leaf ⟨((-435, 7290, -3870), (-2610,
    3555, 6990), (7830, 1590, 2115)), 0, 0, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0222 : BasePool := (.leaf ⟨((3325, -7562, -266), (-6650,
    -3059,
    3838), (-3610, -1330, -7315)), 1, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0223 : BasePool := (.node gPool6p12_pool12_part_0221
    gPool6p12_pool12_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0224 : BasePool := (.leaf ⟨((1537, -8120, -116), (5800,
    1015,
    5800), (-5684, -1160, 5887)), 1, 3, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0225 : BasePool := (.leaf ⟨((-915, -630, -8190), (-6930,
    -4365, 1110),
    (-4410, 6990, -45)), 0, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0226 : BasePool := (.node gPool6p12_pool12_part_0224
    gPool6p12_pool12_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0227 : BasePool := (.node gPool6p12_pool12_part_0223
    gPool6p12_pool12_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0228 : BasePool := (.leaf ⟨((-6525, -4350, -2610),
    (-1110,
    -2925, 7650), (-4950, 6390, 1725)), 0, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0229 : BasePool := (.leaf ⟨((-5149, -5510, -3382), (6118,
    -2755, -4826), (2090, -5510, 5795)), 3, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0230 : BasePool := (.node gPool6p12_pool12_part_0228
    gPool6p12_pool12_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0231 : BasePool := (.leaf ⟨((1805, -2090, 7790), (874,
    -7885, -2318), (8018, 1330, -1501)), 3, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0232 : BasePool := (.leaf ⟨((3885, -5670, -4590), (270,
    -5085,
    6510), (-7290, -3210, -2205)), 0, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0233 : BasePool := (.node gPool6p12_pool12_part_0231
    gPool6p12_pool12_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0234 : BasePool := (.node gPool6p12_pool12_part_0230
    gPool6p12_pool12_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0235 : BasePool := (.node gPool6p12_pool12_part_0227
    gPool6p12_pool12_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0236 : BasePool := (.leaf ⟨((3135, 1368,
    -7524), (-6840, -3135, -3420), (-3420, 7524, -57)), 0, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0237 : BasePool := (.leaf ⟨((-1015, -7192,
    3944), (-8120, 319, -1508), (1160, -4060, -7105)), 1, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0238 : BasePool := (.node gPool6p12_pool12_part_0236
    gPool6p12_pool12_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0239 : BasePool := (.leaf ⟨((-1485, 4050,
    -7050), (4950, -5235, -4050), (-6450, -4950, -1485)), 0, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0240 : BasePool := (.leaf ⟨((3885, 5670,
    -4590), (-270, -5085, -6510), (-7290, 3210, -2205)), 0, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0241 : BasePool := (.node gPool6p12_pool12_part_0239
    gPool6p12_pool12_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0242 : BasePool := (.node gPool6p12_pool12_part_0238
    gPool6p12_pool12_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0243 : BasePool := (.leaf ⟨((-4365, -5970, 3690), (3270,
    2115, 7290), (-6210, 5310, 1245)), 0, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0244 : BasePool := (.leaf ⟨((2835, -6510, 4230), (4890,
    4995, 4410), (-6030, 990, 5565)), 0, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0245 : BasePool := (.node gPool6p12_pool12_part_0243
    gPool6p12_pool12_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0246 : BasePool := (.leaf ⟨((45, 1110, 8190), (6990,
    4365,
    -630), (-4410, 6930, -915)), 0, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0247 : BasePool := (.leaf ⟨((-265,
    7160, -4120), (5720, -2815, -5260), (-5960, -3020, -4865)), 1, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0248 : BasePool := (.node gPool6p12_pool12_part_0246
    gPool6p12_pool12_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0249 : BasePool := (.node gPool6p12_pool12_part_0245
    gPool6p12_pool12_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0250 : BasePool := (.node gPool6p12_pool12_part_0242
    gPool6p12_pool12_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0251 : BasePool := (.node gPool6p12_pool12_part_0235
    gPool6p12_pool12_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0252 : BasePool := (.node gPool6p12_pool12_part_0220
    gPool6p12_pool12_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0253 : BasePool := (.node gPool6p12_pool12_part_0189
    gPool6p12_pool12_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0254 : BasePool := (.node gPool6p12_pool12_part_0126
    gPool6p12_pool12_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0255 : BasePool := (.leaf ⟨((-4295, -140, 7060), (3940,
    -6905, 2260), (5860,
    4540, 3655)), 1, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0256 : BasePool := (.leaf ⟨((7255, 3440, 1960), (-3760,
    4705, 5660), (1240, -5860,
    5695)), 3, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0257 : BasePool := (.node gPool6p12_pool12_part_0255
    gPool6p12_pool12_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0258 : BasePool := (.leaf ⟨((1505, -8060, 1040), (-8060,
    -1345, 1240), (-1040,
    -1240, -8105)), 3, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0259 : BasePool := (.leaf ⟨((3655, -7060, 2260), (5860,
    4295, 3940), (-4540, -140,
    6905)), 3, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0260 : BasePool := (.node gPool6p12_pool12_part_0258
    gPool6p12_pool12_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0261 : BasePool := (.node gPool6p12_pool12_part_0257
    gPool6p12_pool12_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0262 : BasePool := (.leaf ⟨((-7105, 2140, 3640), (-4060,
    -1505, -7040),
    (-1160, -7840, 2345)), 4, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0263 : BasePool := (.leaf ⟨((1485, 7470, 3210), (-7830,
    435,
    2610), (2190,
    -3510, 7155)), 0, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0264 : BasePool := (.node gPool6p12_pool12_part_0262
    gPool6p12_pool12_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0265 : BasePool := (.leaf ⟨((-2205, 7290, 3210), (4590,
    3885, -5670),
    (-6510, 270, -5085)), 0, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0266 : BasePool := (.leaf ⟨((1725, -2610, -7650), (-4950,
    -6525, 1110),
    (-6390, 4350, -2925)), 0, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0267 : BasePool := (.node gPool6p12_pool12_part_0265
    gPool6p12_pool12_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0268 : BasePool := (.node gPool6p12_pool12_part_0264
    gPool6p12_pool12_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0269 : BasePool := (.node gPool6p12_pool12_part_0261
    gPool6p12_pool12_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0270 : BasePool := (.leaf ⟨((4865, -6580, 1160),
    (140, 1535, 8120), (-6680, -4760, 1015)), 1, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0271 : BasePool := (.leaf ⟨((5345, -3760, 5060), (-6160,
    -1705, 5240), (-1340, -7160, -3905)), 1, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0272 : BasePool := (.node gPool6p12_pool12_part_0270
    gPool6p12_pool12_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0273 : BasePool := (.leaf ⟨((1145, -8140, 860),
    (-6940, -505, 4460), (-4340, -1340, -6905)), 1, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0274 : BasePool := (.leaf ⟨((6185, 5480, -160), (1960,
    -1985, 7780), (5120, -5860, -2785)), 1, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0275 : BasePool := (.node gPool6p12_pool12_part_0273
    gPool6p12_pool12_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0276 : BasePool := (.node gPool6p12_pool12_part_0272
    gPool6p12_pool12_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0277 : BasePool := (.leaf ⟨((7615, 580,
    3160), (1340, 6815, -4480), (-2920, 4640, 6185)), 1, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0278 : BasePool := (.leaf ⟨((-4985, 4780, 4540),
    (5660, 185, 6020), (3380, 6740, -3385)), 1, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0279 : BasePool := (.node gPool6p12_pool12_part_0277
    gPool6p12_pool12_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0280 : BasePool := (.leaf ⟨((3455, -6440, 3860),
    (-7160, -4105, -440), (2260, -3160, -7295)), 3, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0281 : BasePool := (.leaf ⟨((5825, 5860, 200), (-860,
    575, 8200), (5800, -5800, 1015)), 3, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0282 : BasePool := (.node gPool6p12_pool12_part_0280
    gPool6p12_pool12_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0283 : BasePool := (.node gPool6p12_pool12_part_0279
    gPool6p12_pool12_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0284 : BasePool := (.node gPool6p12_pool12_part_0276
    gPool6p12_pool12_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0285 : BasePool := (.node gPool6p12_pool12_part_0269
    gPool6p12_pool12_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0286 : BasePool := (.leaf ⟨((8225,
    -800, -140), (-800, -7735, -2800), (140, 2800, -7775)), 4, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0287 : BasePool := (.leaf ⟨((-4985, 6380,
    -1660), (-5860, -3335, 4780), (3020, 4060, 6535)), 4, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0288 : BasePool := (.node gPool6p12_pool12_part_0286
    gPool6p12_pool12_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0289 : BasePool := (.leaf ⟨((7725, 1890,
    2250), (-162, -6045, 5634), (2934, -5310, -5613)), 0, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0290 : BasePool := (.leaf ⟨((-915, -4410, 6930),
    (5418, -5565, -2826), (6174, 4230, 3507)), 0, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0291 : BasePool := (.node gPool6p12_pool12_part_0289
    gPool6p12_pool12_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0292 : BasePool := (.node gPool6p12_pool12_part_0288
    gPool6p12_pool12_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0293 : BasePool := (.leaf ⟨((1683,
    -8070, -594), (4806, 1485, -6558), (6510, 990, 4995)), 0, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0294 : BasePool := (.leaf ⟨((6237, 1650,
    -5166), (2466, -7875, 462), (-4830, -1890, -6435)), 0, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0295 : BasePool := (.node gPool6p12_pool12_part_0293
    gPool6p12_pool12_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0296 : BasePool := (.leaf ⟨((-3357,
    -5970, 4626), (-6174, 5085, 2082), (-4350, -2610, -6525)), 0, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0297 : BasePool := (.leaf ⟨((-2547,
    -2454, 7470), (-7290, -2205, -3210), (2946, -7578, -1485)), 0, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0298 : BasePool := (.node gPool6p12_pool12_part_0296
    gPool6p12_pool12_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0299 : BasePool := (.node gPool6p12_pool12_part_0295
    gPool6p12_pool12_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0300 : BasePool := (.node gPool6p12_pool12_part_0292
    gPool6p12_pool12_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0301 : BasePool := (.leaf ⟨((4323, 5886, -3870), (-1890,
    -3405, -7290), (-6786, 4698, -435)), 0, 4, 19,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0302 : BasePool := (.leaf ⟨((-3885, -5994, 4158), (5670,
    483, 5994), (-4590, 5670, 3885)), 0, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0303 : BasePool := (.node gPool6p12_pool12_part_0301
    gPool6p12_pool12_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0304 : BasePool := (.leaf ⟨((2115, 7290, 3270), (1590,
    -3699, 7218), (7830, -1218, -2349)), 0, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0305 : BasePool := (.leaf ⟨((-2835, 522, 7746), (4890,
    6525,
    1350), (-6030, 5046, -2547)), 0, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0306 : BasePool := (.node gPool6p12_pool12_part_0304
    gPool6p12_pool12_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0307 : BasePool := (.node gPool6p12_pool12_part_0303
    gPool6p12_pool12_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0308 : BasePool := (.leaf ⟨((-5085, 2610, 5970), (-3690,
    -7395, 90), (5370, -2610, 5715)), 0, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0309 : BasePool := (.leaf ⟨((1485, -3210, 7470), (-2190,
    7155, 3510), (-7830, -2610, 435)), 0, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0310 : BasePool := (.node gPool6p12_pool12_part_0308
    gPool6p12_pool12_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0311 : BasePool := (.leaf ⟨((-5085, -270, -6510), (5670,
    3885, -4590), (3210, -7290, -2205)), 0, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0312 : BasePool := (.leaf ⟨((3555, -2610, 6990), (7290,
    -435, -3870), (1590, 7830, 2115)), 0, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0313 : BasePool := (.node gPool6p12_pool12_part_0311
    gPool6p12_pool12_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0314 : BasePool := (.node gPool6p12_pool12_part_0310
    gPool6p12_pool12_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0315 : BasePool := (.node gPool6p12_pool12_part_0307
    gPool6p12_pool12_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0316 : BasePool := (.node gPool6p12_pool12_part_0300
    gPool6p12_pool12_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0317 : BasePool := (.node gPool6p12_pool12_part_0285
    gPool6p12_pool12_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0318 : BasePool := (.leaf ⟨((-3385, 6020, -4540), (6740,
    185, -4780), (-3380,
    -5660, -4985)), 1, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0319 : BasePool := (.leaf ⟨((1985, -5860, 5480), (7780,
    2785, 160), (-1960, 5120,
    6185)), 1, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0320 : BasePool := (.node gPool6p12_pool12_part_0318
    gPool6p12_pool12_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0321 : BasePool := (.leaf ⟨((5575, 6100, -140), (-1700,
    1735, 7900), (5860, -5300,
    2425)), 1, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0322 : BasePool := (.leaf ⟨((-2785, 580, 7760), (-4540,
    -6815, -1120), (6320, -4640,
    2615)), 3, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0323 : BasePool := (.node gPool6p12_pool12_part_0321
    gPool6p12_pool12_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0324 : BasePool := (.node gPool6p12_pool12_part_0320
    gPool6p12_pool12_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0325 : BasePool := (.leaf ⟨((-6815, -4540, 1120), (580,
    -2785, -7760),
    (4640, -6320, 2615)), 3, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0326 : BasePool := (.leaf ⟨((-185, -7540, -3380), (-1820,
    3335, -7340),
    (8060, 580, -1735)), 3, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0327 : BasePool := (.node gPool6p12_pool12_part_0325
    gPool6p12_pool12_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0328 : BasePool := (.leaf ⟨((-3415, 2320, 7160), (-2960,
    6815, -3620),
    (-6920, -4060, -1985)), 3, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0329 : BasePool := (.leaf ⟨((5335, 5960, 2080), (6280,
    -4735, -2540),
    (-640, 3220, -7585)), 3, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0330 : BasePool := (.node gPool6p12_pool12_part_0328
    gPool6p12_pool12_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0331 : BasePool := (.node gPool6p12_pool12_part_0327
    gPool6p12_pool12_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0332 : BasePool := (.node gPool6p12_pool12_part_0324
    gPool6p12_pool12_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0333 : BasePool := (.leaf ⟨((-2135, 1880, -7760),
    (7640, 2815, -1420), (2320, -7540, -2465)), 3, 0, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0334 : BasePool := (.leaf ⟨((-505, 8140, -1340),
    (-6940, -1145, -4340), (-4460, 860, 6905)), 4, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0335 : BasePool := (.node gPool6p12_pool12_part_0333
    gPool6p12_pool12_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0336 : BasePool := (.leaf ⟨((4985, 5860, -3020),
    (-6380, 3335, -4060), (-1660, 4780, 6535)), 4, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0337 : BasePool := (.leaf ⟨((-7255, 3760, 1240),
    (3440, 4705, 5860), (1960, 5660, -5695)), 4, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0338 : BasePool := (.node gPool6p12_pool12_part_0336
    gPool6p12_pool12_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0339 : BasePool := (.node gPool6p12_pool12_part_0335
    gPool6p12_pool12_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0340 : BasePool := (.leaf ⟨((2349,
    -2610, 7482), (-4830, 5715, 3510), (-6282, -5370, 99)), 0, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0341 : BasePool := (.leaf ⟨((1245, -6210,
    5310), (3618, 5235, 5274), (-7326, 1530, 3507)), 0, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0342 : BasePool := (.node gPool6p12_pool12_part_0340
    gPool6p12_pool12_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0343 : BasePool := (.leaf ⟨((-483, 5670,
    -5994), (5994, -3885, -4158), (-5670, -4590, -3885)), 0, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0344 : BasePool := (.leaf ⟨((7155, 3510,
    2190), (-1002, 5715, -5886), (-4014, 4830, 5373)), 0, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0345 : BasePool := (.node gPool6p12_pool12_part_0343
    gPool6p12_pool12_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0346 : BasePool := (.node gPool6p12_pool12_part_0342
    gPool6p12_pool12_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0347 : BasePool := (.node gPool6p12_pool12_part_0339
    gPool6p12_pool12_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0348 : BasePool := (.node gPool6p12_pool12_part_0332
    gPool6p12_pool12_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0349 : BasePool := (.leaf ⟨((-3507, 6930, -2826), (6174,
    915, -5418), (-4230, -4410, -5565)), 0, 2, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0350 : BasePool := (.leaf ⟨((3885, 7290, -270), (1782,
    -1245, -7974), (-7074, 3690, -2157)), 0, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0351 : BasePool := (.node gPool6p12_pool12_part_0349
    gPool6p12_pool12_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0352 : BasePool := (.leaf ⟨((-2925, 6390, -4350), (3702,
    -2925, -6786), (-6786, -4350, -1827)), 0, 3, 5,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0353 : BasePool := (.leaf ⟨((-4077, 6930, -1914), (-5214,
    -4365, -4698), (-4950, -1110, 6525)), 0, 3, 11,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0354 : BasePool := (.node gPool6p12_pool12_part_0352
    gPool6p12_pool12_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0355 : BasePool := (.node gPool6p12_pool12_part_0351
    gPool6p12_pool12_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0356 : BasePool := (.leaf ⟨((3885, 4590, 5670), (-4158,
    -3885, 5994), (5994, -5670, 483)), 0,
    3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0357 : BasePool := (.leaf ⟨((-861, -702, -8190), (702,
    -8211, 630), (-8190, -630, 915)), 0, 4, 10,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0358 : BasePool := (.node gPool6p12_pool12_part_0356
    gPool6p12_pool12_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0359 : BasePool := (.leaf ⟨((5571, 4722, -3870), (-1278,
    -4221, -6990), (-5970, 5310, -2115)), 0, 4,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0360 : BasePool := (.leaf ⟨((2115, -5970, 5310), (-7794,
    -333, 2730), (-1758, -5706, -5715)), 0, 4, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0361 : BasePool := (.node gPool6p12_pool12_part_0359
    gPool6p12_pool12_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0362 : BasePool := (.node gPool6p12_pool12_part_0358
    gPool6p12_pool12_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0363 : BasePool := (.node gPool6p12_pool12_part_0355
    gPool6p12_pool12_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0364 : BasePool := (.leaf ⟨((333, -7794, -2730), (-5970,
    -2115, 5310), (-5706, 1758,
    -5715)), 0, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0365 : BasePool := (.leaf ⟨((-1731, 4158, 6930), (-4158,
    5619, -4410), (-6930, -4410,
    915)), 0, 4, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0366 : BasePool := (.node gPool6p12_pool12_part_0364
    gPool6p12_pool12_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0367 : BasePool := (.leaf ⟨((4365, -4698, 5214), (1110,
    6525, 4950), (-6930, -1914,
    4077)), 0, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0368 : BasePool := (.leaf ⟨((1485, -7830, 2190), (7050,
    2349, 3618), (-4050, 1218, 7101)),
    0, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0369 : BasePool := (.node gPool6p12_pool12_part_0367
    gPool6p12_pool12_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0370 : BasePool := (.node gPool6p12_pool12_part_0366
    gPool6p12_pool12_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0371 : BasePool := (.leaf ⟨((7423, 2920, 2164), (2360,
    -7615, 2180), (2764, -1340,
    -7673)), 1, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0372 : BasePool := (.leaf ⟨((7105, 4060, -1160), (-4196,
    6535, -2828), (-472, 3020,
    7679)), 1, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0373 : BasePool := (.node gPool6p12_pool12_part_0371
    gPool6p12_pool12_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0374 : BasePool := (.leaf ⟨((-1537, -7540, -3016), (7540,
    -185, -3380), (3016,
    -3380, 6913)), 1, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0375 : BasePool := (.leaf ⟨((-2311, 7580, 2348), (1348,
    2785, -7664), (-7820,
    -1760, -2015)), 1, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0376 : BasePool := (.node gPool6p12_pool12_part_0374
    gPool6p12_pool12_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0377 : BasePool := (.node gPool6p12_pool12_part_0373
    gPool6p12_pool12_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0378 : BasePool := (.node gPool6p12_pool12_part_0370
    gPool6p12_pool12_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0379 : BasePool := (.node gPool6p12_pool12_part_0363
    gPool6p12_pool12_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0380 : BasePool := (.node gPool6p12_pool12_part_0348
    gPool6p12_pool12_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0381 : BasePool := (.node gPool6p12_pool12_part_0317
    gPool6p12_pool12_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0382 : BasePool := (.leaf ⟨((-4345, -5740, -4060),
    (-7028,
    3679, 2320), (196, 4672, -6815)), 1, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0383 : BasePool := (.leaf ⟨((65,
    -3640, -7420), (-6440, -4673, 2236), (-5180, 5764, -2873)), 1, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0384 : BasePool := (.node gPool6p12_pool12_part_0382
    gPool6p12_pool12_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0385 : BasePool := (.leaf ⟨((-2345, 3448, -7136), (-1160,
    -7511, -3248), (-7840, 80, 2615)), 1, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0386 : BasePool := (.leaf ⟨((-6185, 3160, 4480), (-1960,
    5033, -6256), (-5120, -5744, -3017)), 1, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0387 : BasePool := (.node gPool6p12_pool12_part_0385
    gPool6p12_pool12_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0388 : BasePool := (.node gPool6p12_pool12_part_0384
    gPool6p12_pool12_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0389 : BasePool := (.leaf ⟨((2465, -2320, -7540), (6880,
    -3233, 3244), (-3860, -7244, 967)), 1, 6, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0390 : BasePool := (.leaf ⟨((6559, 4100, -2912), (3812,
    -7175, -1516), (-3280, -140, -7585)), 3, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0391 : BasePool := (.node gPool6p12_pool12_part_0389
    gPool6p12_pool12_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0392 : BasePool := (.leaf ⟨((-5641, 2920, 5288), (1688,
    -6185, 5216), (5800, 4640, 3625)), 3, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0393 : BasePool := (.leaf ⟨((-319, 2020, -8008), (-1508,
    7865, 2044), (8120, 1540, 65)), 3, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0394 : BasePool := (.node gPool6p12_pool12_part_0392
    gPool6p12_pool12_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0395 : BasePool := (.node gPool6p12_pool12_part_0391
    gPool6p12_pool12_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0396 : BasePool := (.node gPool6p12_pool12_part_0388
    gPool6p12_pool12_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0397 : BasePool := (.leaf ⟨((-6625, -3536, 3452), (4640,
    -2465, 6380), (-1700, 7052, 3961)), 3, 5,
    6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0398 : BasePool := (.leaf ⟨((-4417, -4100, 5656), (5380,
    -6265, -340), (4456, 3500, 6017)), 4, 3, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0399 : BasePool := (.node gPool6p12_pool12_part_0397
    gPool6p12_pool12_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0400 : BasePool := (.leaf ⟨((2593, -5824, -5260), (7024,
    4193, -1180), (3500, -4100, 6265)), 4, 4,
    1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0401 : BasePool := (.leaf ⟨((-1799, -868, -8020), (-7780,
    -1985, 1960), (-2132, 7976, -385)), 4, 4, 2,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0402 : BasePool := (.node gPool6p12_pool12_part_0400
    gPool6p12_pool12_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0403 : BasePool := (.node gPool6p12_pool12_part_0399
    gPool6p12_pool12_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0404 : BasePool := (.leaf ⟨((4345, -4060, -5740), (6692,
    319, 4840), (-2156, -7192, 3455)),
    4, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0405 : BasePool := (.leaf ⟨((-7967, -1744, 1340), (1856,
    -8033, 580), (1180, 860, 8135)), 4, 4, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0406 : BasePool := (.node gPool6p12_pool12_part_0404
    gPool6p12_pool12_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0407 : BasePool := (.leaf ⟨((-3905, -7192, -1156), (7160,
    -4031, 892), (-1340, -580, 8135)), 4, 5, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0408 : BasePool := (.leaf ⟨((1735, -6100, 5300), (7340,
    3457, 1576), (-3380, 4376, 6143)), 4, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0409 : BasePool := (.node gPool6p12_pool12_part_0407
    gPool6p12_pool12_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0410 : BasePool := (.node gPool6p12_pool12_part_0406
    gPool6p12_pool12_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0411 : BasePool := (.node gPool6p12_pool12_part_0403
    gPool6p12_pool12_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0412 : BasePool := (.node gPool6p12_pool12_part_0396
    gPool6p12_pool12_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0413 : BasePool := (.leaf ⟨((2425, 4628, 6404), (-5300,
    5921, -2272), (-5860, -3440,
    4705)), 4, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0414 : BasePool := (.leaf ⟨((1415, 4708, -6644), (-220,
    -6719, -4808), (-8140, 1000,
    -1025)), 4, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0415 : BasePool := (.node gPool6p12_pool12_part_0413
    gPool6p12_pool12_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0416 : BasePool := (.leaf ⟨((2755, -1102, 7714), (5510,
    6061, -1102), (-5510,
    5510, 2755)), 3, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0417 : BasePool := (.leaf ⟨((-5985, 4560, -3420), (0,
    -4959,
    -6612), (-5700, -4788,
    3591)), 0, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0418 : BasePool := (.node gPool6p12_pool12_part_0416
    gPool6p12_pool12_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0419 : BasePool := (.node gPool6p12_pool12_part_0415
    gPool6p12_pool12_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0420 : BasePool := (.leaf ⟨((5985, 0, 5700), (-4560,
    -4959,
    4788), (3420,
    -6612, -3591)), 0, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0421 : BasePool := (.leaf ⟨((6061, -3230, -4598), (1102,
    7315, -3686), (5510, 2090,
    5795)), 1, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0422 : BasePool := (.node gPool6p12_pool12_part_0420
    gPool6p12_pool12_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0423 : BasePool := (.leaf ⟨((-6003, 4350, -3654), (1854,
    6525, 4722), (5370, 2610,
    -5715)), 0, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0424 : BasePool := (.leaf ⟨((-1677, 7470, 3114), (6786,
    -435, 4698), (4410, 3510, -6045)),
    0, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0425 : BasePool := (.node gPool6p12_pool12_part_0423
    gPool6p12_pool12_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0426 : BasePool := (.node gPool6p12_pool12_part_0422
    gPool6p12_pool12_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0427 : BasePool := (.node gPool6p12_pool12_part_0419
    gPool6p12_pool12_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0428 : BasePool := (.leaf ⟨((-4365, -1110, -6930), (4698,
    -6525, -1914),
    (-5214, -4950, 4077)), 0, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0429 : BasePool := (.leaf ⟨((-2835, 522, -7746), (4890,
    6525, -1350), (6030,
    -5046, -2547)), 0, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0430 : BasePool := (.node gPool6p12_pool12_part_0428
    gPool6p12_pool12_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0431 : BasePool := (.leaf ⟨((-2041, -6700, 4388), (-7988,
    1375, -1616),
    (580, -4640, -6815)), 1, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0432 : BasePool := (.leaf ⟨((4255, -7076, -368), (-5060,
    -3335, 5620),
    (-4960, -2668, -6049)), 1, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0433 : BasePool := (.node gPool6p12_pool12_part_0431
    gPool6p12_pool12_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0434 : BasePool := (.node gPool6p12_pool12_part_0430
    gPool6p12_pool12_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0435 : BasePool := (.leaf ⟨((-4103, -6796, 2300), (5996,
    -4703, -3200), (3940, 80, 7265)), 4, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0436 : BasePool := (.leaf ⟨((-3335, 6380, -4060), (1460,
    4897,
    6496), (7420, 1904, -3103)), 4, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0437 : BasePool := (.node gPool6p12_pool12_part_0435
    gPool6p12_pool12_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0438 : BasePool := (.leaf ⟨((2465, 2320, 7540), (4640,
    -6815,
    580), (6380, 4060, -3335)), 4, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0439 : BasePool := (.leaf ⟨((-6525, -2610, -4350), (-522,
    7395, -3654),
    (5046, -2610, -6003)), 0, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0440 : BasePool := (.node gPool6p12_pool12_part_0438
    gPool6p12_pool12_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0441 : BasePool := (.node gPool6p12_pool12_part_0437
    gPool6p12_pool12_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0442 : BasePool := (.node gPool6p12_pool12_part_0434
    gPool6p12_pool12_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0443 : BasePool := (.node gPool6p12_pool12_part_0427
    gPool6p12_pool12_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0444 : BasePool := (.node gPool6p12_pool12_part_0412
    gPool6p12_pool12_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0445 : BasePool := (.leaf ⟨((-3135,
    -6840, -3420), (-6840, 855, 4560), (-3420, 4560, -5985)), 0, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0446 : BasePool := (.leaf ⟨((-2465,
    -4640, -6380), (4640, 4553, -5104), (6380, -5104, 1247)), 1, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0447 : BasePool := (.node gPool6p12_pool12_part_0445
    gPool6p12_pool12_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0448 : BasePool := (.leaf ⟨((-3335, -4060, 6380), (6380,
    2233, 4756), (-4060, 6844, 2233)), 4, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0449 : BasePool := (.leaf ⟨((7277, -190, 3914), (-1330,
    -7885, 2090), (3686, -2470, -6973)), 1, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0450 : BasePool := (.node gPool6p12_pool12_part_0448
    gPool6p12_pool12_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0451 : BasePool := (.node gPool6p12_pool12_part_0447
    gPool6p12_pool12_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0452 : BasePool := (.leaf ⟨((-385, -6380, -5240), (-7060,
    -2465, 3520), (-4280, 4640, -5335)), 4, 0, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0453 : BasePool := (.leaf ⟨((-1985, -7160, -3620),
    (-6920,
    3415, -2960), (4060, 2320, -6815)), 1, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0454 : BasePool := (.node gPool6p12_pool12_part_0452
    gPool6p12_pool12_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0455 : BasePool := (.leaf ⟨((1827, -6990, 4014), (-6786,
    -3555, -3102), (4350, -2610, -6525)), 0, 3, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0456 : BasePool := (.leaf ⟨((-7395, -90, -3690), (-3654,
    1347, 7290), (522, 8154, -1245)), 0, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0457 : BasePool := (.node gPool6p12_pool12_part_0455
    gPool6p12_pool12_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0458 : BasePool := (.node gPool6p12_pool12_part_0454
    gPool6p12_pool12_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0459 : BasePool := (.node gPool6p12_pool12_part_0451
    gPool6p12_pool12_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0460 : BasePool := (.leaf ⟨((319, -6692, 4840), (4060,
    4345,
    5740), (-7192, 2156, 3455)), 1,
    4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0461 : BasePool := (.leaf ⟨((-2615, 1120, -7760), (7840,
    457, -2576), (80, -8176, -1207)), 1, 6, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0462 : BasePool := (.node gPool6p12_pool12_part_0460
    gPool6p12_pool12_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0463 : BasePool := (.leaf ⟨((2755, 7714, -1102), (-5510,
    2755, 5510), (5510, -1102, 6061)), 2, 6, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0464 : BasePool := (.leaf ⟨((-7353, -3420, -1596),
    (-1596,
    5985, -5472), (3420, -4560, -5985)), 0, 3, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0465 : BasePool := (.node gPool6p12_pool12_part_0463
    gPool6p12_pool12_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0466 : BasePool := (.node gPool6p12_pool12_part_0462
    gPool6p12_pool12_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0467 : BasePool := (.leaf ⟨((-3325, -5890, 4750), (3610,
    3325, 6650), (-6650, 4750, 1235)),
    2, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0468 : BasePool := (.leaf ⟨((-5795, -190, -5890), (5510,
    2755, -5510), (2090, -7790, -1805)), 4, 0,
    0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0469 : BasePool := (.node gPool6p12_pool12_part_0467
    gPool6p12_pool12_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0470 : BasePool := (.leaf ⟨((6525, 4350, -2610), (1110,
    2925, 7650), (4950, -6390, 1725)), 0, 0,
    20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0471 : BasePool := (.leaf ⟨((1725, 4950, 6390), (-2610,
    6525, -4350), (-7650, -1110, 2925)), 0, 0, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0472 : BasePool := (.node gPool6p12_pool12_part_0470
    gPool6p12_pool12_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0473 : BasePool := (.node gPool6p12_pool12_part_0469
    gPool6p12_pool12_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0474 : BasePool := (.node gPool6p12_pool12_part_0466
    gPool6p12_pool12_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0475 : BasePool := (.node gPool6p12_pool12_part_0459
    gPool6p12_pool12_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0476 : BasePool := (.leaf ⟨((5235, -3618, 5274), (-6210,
    -1245, 5310),
    (-1530, -7326, -3507)), 0, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0477 : BasePool := (.leaf ⟨((2835, 4890, 6030), (-7290,
    -531, 3858), (2670,
    -6642, 4131)), 0, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0478 : BasePool := (.node gPool6p12_pool12_part_0476
    gPool6p12_pool12_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0479 : BasePool := (.leaf ⟨((6525, 2610, 4350), (1350,
    -7725, 2610), (4890,
    -1350, -6525)), 0, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0480 : BasePool := (.leaf ⟨((-6215, -5060, 2020), (4820,
    -6535, -1540), (2540, 20,
    7865)), 1, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0481 : BasePool := (.node gPool6p12_pool12_part_0479
    gPool6p12_pool12_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0482 : BasePool := (.node gPool6p12_pool12_part_0478
    gPool6p12_pool12_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0483 : BasePool := (.leaf ⟨((-4295, 7060, -140), (5860,
    3655, 4540), (3940,
    2260, -6905)), 1, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0484 : BasePool := (.leaf ⟨((2975, -7360, 2300), (7360,
    1975, -3200), (2300, 3200,
    7265)), 1, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0485 : BasePool := (.node gPool6p12_pool12_part_0483
    gPool6p12_pool12_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0486 : BasePool := (.leaf ⟨((-7105, -4060, -1160),
    (-2140,
    1505, 7840), (-3640,
    7040, -2345)), 2, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0487 : BasePool := (.leaf ⟨((-4985, 3380, -5660), (4540,
    -3385, -6020), (-4780,
    -6740, 185)), 3, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0488 : BasePool := (.node gPool6p12_pool12_part_0486
    gPool6p12_pool12_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0489 : BasePool := (.node gPool6p12_pool12_part_0485
    gPool6p12_pool12_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0490 : BasePool := (.node gPool6p12_pool12_part_0482
    gPool6p12_pool12_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0491 : BasePool := (.leaf ⟨((-6815, -2320, -4060), (3760,
    -6985, -2320), (-2780, -3760, 6815)), 4, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0492 : BasePool := (.leaf ⟨((-7615, -1340, 2920), (580,
    6815,
    4640), (-3160, 4480, -6185)), 4, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0493 : BasePool := (.node gPool6p12_pool12_part_0491
    gPool6p12_pool12_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0494 : BasePool := (.leaf ⟨((-3507, -6930, 2826), (-6174,
    915, -5418), (4230, -4410, -5565)), 0, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0495 : BasePool := (.leaf ⟨((-4563, 3270, -6066), (6534,
    4365,
    -2562), (2190, -6210, -4995)), 0, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0496 : BasePool := (.node gPool6p12_pool12_part_0494
    gPool6p12_pool12_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0497 : BasePool := (.node gPool6p12_pool12_part_0493
    gPool6p12_pool12_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0498 : BasePool := (.leaf ⟨((7725, 2250, 1890),
    (-666, -3837, 7290), (2862, -6966, -3405)), 0, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0499 : BasePool := (.leaf ⟨((45, 8190, -1110), (-2946,
    1053, 7650), (7722, 354, 2925)), 0, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0500 : BasePool := (.node gPool6p12_pool12_part_0498
    gPool6p12_pool12_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0501 : BasePool := (.leaf ⟨((3123, -7314, 2250), (-7650,
    -2925, 1110), (-186, -2502, -7875)), 0, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0502 : BasePool := (.leaf ⟨((7725, 1350, 2610), (-2646,
    3,
    7830), (1278, -8154, 435)), 0, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0503 : BasePool := (.node gPool6p12_pool12_part_0501
    gPool6p12_pool12_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0504 : BasePool := (.node gPool6p12_pool12_part_0500
    gPool6p12_pool12_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0505 : BasePool := (.node gPool6p12_pool12_part_0497
    gPool6p12_pool12_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0506 : BasePool := (.node gPool6p12_pool12_part_0490
    gPool6p12_pool12_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0507 : BasePool := (.node gPool6p12_pool12_part_0475
    gPool6p12_pool12_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0508 : BasePool := (.node gPool6p12_pool12_part_0444
    gPool6p12_pool12_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0509 : BasePool := (.node gPool6p12_pool12_part_0381
    gPool6p12_pool12_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p12_pool12_part_0510 : BasePool := (.node gPool6p12_pool12_part_0254
    gPool6p12_pool12_part_0509)

/-- Generated certificate root. -/
noncomputable def pool12 : BasePool := gPool6p12_pool12_part_0510

theorem pool12_ok : poolValid 19 29 dirs19 dirs29 pool12 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
