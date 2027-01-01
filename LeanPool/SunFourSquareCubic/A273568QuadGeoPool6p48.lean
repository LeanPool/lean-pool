/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p48 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool48` for the quad geo pool6p48 case. -/
noncomputable abbrev gPool6p48_pool48_part_0000 : BasePool := (.leaf ⟨((7255, 3760, -1240), (3440,
    -4705, 5860), (1960, -5660, -5695)), 2, 0, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0001 : BasePool := (.leaf ⟨((5975, 5200, 2360), (-4400,
    2015,
    6700), (3640, -6100, 4225)), 3, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0002 : BasePool := (.node gPool6p48_pool48_part_0000
    gPool6p48_pool48_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0003 : BasePool := (.leaf ⟨((-8225, 640, 500), (-16,
    -5215,
    6412), (812, 6380, 5191)), 2, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0004 : BasePool := (.leaf ⟨((7735, -1760, -2320), (-800,
    5047, -6496),
    (2800, 6304, 4553)), 2, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0005 : BasePool := (.node gPool6p48_pool48_part_0003
    gPool6p48_pool48_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0006 : BasePool := (.node gPool6p48_pool48_part_0002
    gPool6p48_pool48_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0007 : BasePool := (.leaf ⟨((8159, 1312, 140), (1040,
    -5855,
    -5740), (-812, 5684, -5945)), 3, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0008 : BasePool := (.leaf ⟨((343, -8200, -976), (1160,
    1015,
    -8120),
    (8176, 200, 1193)), 4, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0009 : BasePool := (.node gPool6p48_pool48_part_0007
    gPool6p48_pool48_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0010 : BasePool := (.leaf ⟨((-2465, -4640, 6380), (-7424,
    3625, -232),
    (-2668, -5800, -5249)), 2, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0011 : BasePool := (.leaf ⟨((1501, 7790, 2318), (8018,
    -1805, 874), (1330,
    2090, -7885)), 4, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0012 : BasePool := (.node gPool6p48_pool48_part_0010
    gPool6p48_pool48_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0013 : BasePool := (.node gPool6p48_pool48_part_0009
    gPool6p48_pool48_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0014 : BasePool := (.node gPool6p48_pool48_part_0006
    gPool6p48_pool48_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0015 : BasePool := (.leaf ⟨((-7885, 1330, 2090), (2318,
    1501, 7790), (874, 8018, -1805)), 3, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0016 : BasePool := (.leaf ⟨((-8095, 640, 1540), (160,
    7895,
    -2440), (-1660, -2360, -7745)), 4, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0017 : BasePool := (.node gPool6p48_pool48_part_0015
    gPool6p48_pool48_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0018 : BasePool := (.leaf ⟨((4031, 5800, -4292), (-7192,
    3625, -1856), (580, 4640, 6815)), 4, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0019 : BasePool := (.leaf ⟨((5945, -140, -5740), (-4060,
    -5945,
    -4060), (-4060, 5740, -4345)), 3, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0020 : BasePool := (.node gPool6p48_pool48_part_0018
    gPool6p48_pool48_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0021 : BasePool := (.node gPool6p48_pool48_part_0017
    gPool6p48_pool48_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0022 : BasePool := (.leaf ⟨((3935, 7120, 1460),
    (-3760, 3415, -6520), (-6220, 2440, 4865)), 3, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0023 : BasePool := (.leaf ⟨((915, 8190, -630), (-2898,
    915, 7686), (7686, -630, 2973)), 0, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0024 : BasePool := (.node gPool6p48_pool48_part_0022
    gPool6p48_pool48_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0025 : BasePool := (.leaf ⟨((-4563, 2190, 6534), (-6066,
    -4995, -2562), (3270, -6210, 4365)), 0, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0026 : BasePool := (.leaf ⟨((-8109, 462, -1530), (-162,
    -8109, -1590), (-1590, -1530, 7965)), 0, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0027 : BasePool := (.node gPool6p48_pool48_part_0025
    gPool6p48_pool48_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0028 : BasePool := (.node gPool6p48_pool48_part_0024
    gPool6p48_pool48_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0029 : BasePool := (.node gPool6p48_pool48_part_0021
    gPool6p48_pool48_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0030 : BasePool := (.node gPool6p48_pool48_part_0014
    gPool6p48_pool48_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0031 : BasePool := (.leaf ⟨((-6521, -4460, -2428), (-428,
    -3455, 7496), (-5060, 6040, 2495)), 2, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0032 : BasePool := (.leaf ⟨((-1415, 8140, -220), (-6644,
    -1025, 4808), (4708, 1000, 6719)), 2, 2, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0033 : BasePool := (.node gPool6p48_pool48_part_0031
    gPool6p48_pool48_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0034 : BasePool := (.leaf ⟨((3625, 7400, 640), (-232,
    -599,
    8240), (7424, -3632, -55)), 3, 4, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0035 : BasePool := (.leaf ⟨((-5921, -4372, -3760),
    (-3380,
    -1735, 7340), (-4672, 6796, -545)), 4, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0036 : BasePool := (.node gPool6p48_pool48_part_0034
    gPool6p48_pool48_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0037 : BasePool := (.node gPool6p48_pool48_part_0033
    gPool6p48_pool48_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0038 : BasePool := (.leaf ⟨((4225, -6100, -3640), (-2132,
    2951, -7420), (6776, 4732, -65)), 4, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0039 : BasePool := (.leaf ⟨((319, 4060, 7192), (1508,
    -7105,
    3944), (8120, 1160, -1015)), 1, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0040 : BasePool := (.node gPool6p48_pool48_part_0038
    gPool6p48_pool48_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0041 : BasePool := (.leaf ⟨((-7295, 440, 3860), (3160,
    -4105, 6440), (2260, 7160, 3455)), 4, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0042 : BasePool := (.leaf ⟨((-2135, -7640, 2320), (1880,
    -2815, -7540), (7760, -1420, 2465)), 1, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0043 : BasePool := (.node gPool6p48_pool48_part_0041
    gPool6p48_pool48_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0044 : BasePool := (.node gPool6p48_pool48_part_0040
    gPool6p48_pool48_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0045 : BasePool := (.node gPool6p48_pool48_part_0037
    gPool6p48_pool48_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0046 : BasePool := (.leaf ⟨((-3385, -4540, 6020), (-3380,
    -4985, -5660), (6740, -4780, 185)), 1, 0,
    5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0047 : BasePool := (.leaf ⟨((4995, -4890, 4410), (-4698,
    -6525, -1914), (4614, -1350, -6723)), 0, 2, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0048 : BasePool := (.node gPool6p48_pool48_part_0046
    gPool6p48_pool48_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0049 : BasePool := (.leaf ⟨((377, -3364, -7540), (6364,
    4927, -1880), (5260, -5720, 2815)), 1, 1, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0050 : BasePool := (.leaf ⟨((4001, 1568, -7060), (-2800,
    7775, 140), (6668, 2324, 4295)), 1, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0051 : BasePool := (.node gPool6p48_pool48_part_0049
    gPool6p48_pool48_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0052 : BasePool := (.node gPool6p48_pool48_part_0048
    gPool6p48_pool48_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0053 : BasePool := (.leaf ⟨((-575, -860, 8200), (1124,
    8135,
    932), (-8168, 1180, -449)), 1, 2, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0054 : BasePool := (.leaf ⟨((7673, 1340, -2764), (-2180,
    7615, -2360), (2164, 2920, 7423)), 1, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0055 : BasePool := (.node gPool6p48_pool48_part_0053
    gPool6p48_pool48_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0056 : BasePool := (.leaf ⟨((-2015, -4400, 6700), (-8000,
    673, -1964), (500, -6964, -4423)), 1, 6, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0057 : BasePool := (.leaf ⟨((4865, -2440, 6220), (-2744,
    -7745, -892), (6092, -1540, -5369)), 2, 2, 15,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0058 : BasePool := (.node gPool6p48_pool48_part_0056
    gPool6p48_pool48_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0059 : BasePool := (.node gPool6p48_pool48_part_0055
    gPool6p48_pool48_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0060 : BasePool := (.node gPool6p48_pool48_part_0052
    gPool6p48_pool48_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0061 : BasePool := (.node gPool6p48_pool48_part_0045
    gPool6p48_pool48_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0062 : BasePool := (.node gPool6p48_pool48_part_0030
    gPool6p48_pool48_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0063 : BasePool := (.leaf ⟨((-5951, 4168, -3940), (200,
    5825, 5860),
    (5732, 4124, -4295)), 2, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0064 : BasePool := (.leaf ⟨((2465, -7052, 3536), (6380,
    3961, 3452), (-4640,
    1700, 6625)), 3, 6, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0065 : BasePool := (.node gPool6p48_pool48_part_0063
    gPool6p48_pool48_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0066 : BasePool := (.leaf ⟨((-575, -3100, 7640), (-2852,
    -7111, -3100),
    (7736, -2852, -575)), 4, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0067 : BasePool := (.leaf ⟨((319, -4840, 6692), (7192,
    3455,
    2156), (-4060,
    5740, 4345)), 4, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0068 : BasePool := (.node gPool6p48_pool48_part_0066
    gPool6p48_pool48_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0069 : BasePool := (.node gPool6p48_pool48_part_0065
    gPool6p48_pool48_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0070 : BasePool := (.leaf ⟨((-1271, 7160, -3928), (-8072,
    -1705,
    -496), (-1240, 3760, 7255)), 4, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0071 : BasePool := (.leaf ⟨((-8191, 88, -1100), (440,
    -7295,
    -3860),
    (-1012, -3884, 7225)), 4, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0072 : BasePool := (.node gPool6p48_pool48_part_0070
    gPool6p48_pool48_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0073 : BasePool := (.leaf ⟨((-4127, 6236, -3520), (764,
    4423, 6940),
    (7120, 3140, -2785)), 4, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0074 : BasePool := (.leaf ⟨((6815, -4676, -32), (4060,
    5945,
    -4060), (2320,
    3332, 7199)), 4, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0075 : BasePool := (.node gPool6p48_pool48_part_0073
    gPool6p48_pool48_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0076 : BasePool := (.node gPool6p48_pool48_part_0072
    gPool6p48_pool48_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0077 : BasePool := (.node gPool6p48_pool48_part_0069
    gPool6p48_pool48_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0078 : BasePool := (.leaf ⟨((-377, 8236, 580), (3364,
    -377,
    7540), (7540, 580, -3335)), 1, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0079 : BasePool := (.leaf ⟨((6061, 3002, -4750), (-5510,
    1805, -5890),
    (-1102, 7486, 3325)), 4, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0080 : BasePool := (.node gPool6p48_pool48_part_0078
    gPool6p48_pool48_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0081 : BasePool := (.leaf ⟨((-6265, 3500, 4100), (-4100,
    -7175,
    -140), (3500, -2140, 7175)), 1, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0082 : BasePool := (.leaf ⟨((1337, -4084, -7060), (1484,
    -6913,
    4280), (-8020, -1960, -385)), 1, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0083 : BasePool := (.node gPool6p48_pool48_part_0081
    gPool6p48_pool48_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0084 : BasePool := (.node gPool6p48_pool48_part_0080
    gPool6p48_pool48_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0085 : BasePool := (.leaf ⟨((-265, -4120, 7160),
    (-1000, 7127, 4064), (-8200, -736, -727)), 1, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0086 : BasePool := (.leaf ⟨((-5855, -332, -5824),
    (-5740, 1799, 5668), (1040, 8060, -1505)), 2, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0087 : BasePool := (.node gPool6p48_pool48_part_0085
    gPool6p48_pool48_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0088 : BasePool := (.leaf ⟨((3555, 6990, -2610),
    (1590, 2115, 7830), (7290, -3870, -435)), 0, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0089 : BasePool := (.leaf ⟨((8105, -1240, -1040), (88,
    5641, -6040), (1616, 5912, 5545)), 2, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0090 : BasePool := (.node gPool6p48_pool48_part_0088
    gPool6p48_pool48_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0091 : BasePool := (.node gPool6p48_pool48_part_0087
    gPool6p48_pool48_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0092 : BasePool := (.node gPool6p48_pool48_part_0084
    gPool6p48_pool48_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0093 : BasePool := (.node gPool6p48_pool48_part_0077
    gPool6p48_pool48_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0094 : BasePool := (.leaf ⟨((7277, -3686, -1330), (3914,
    6973, 2090), (190, -2470, 7885)), 3, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0095 : BasePool := (.leaf ⟨((-1805, -5890, 5510), (4978,
    3629, 5510), (-6346, 4522, 2755)), 4, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0096 : BasePool := (.node gPool6p48_pool48_part_0094
    gPool6p48_pool48_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0097 : BasePool := (.leaf ⟨((505, 1340, -8140), (4460,
    -6905, -860), (-6940, -4340, -1145)), 4, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0098 : BasePool := (.leaf ⟨((-8189, -190, 1102), (-1102,
    2755, -7714), (-190, -7790, -2755)), 3, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0099 : BasePool := (.node gPool6p48_pool48_part_0097
    gPool6p48_pool48_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0100 : BasePool := (.node gPool6p48_pool48_part_0096
    gPool6p48_pool48_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0101 : BasePool := (.leaf ⟨((-505, -4460, 6940), (1340,
    -6905, -4340), (8140, 860, 1145)), 4, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0102 : BasePool := (.leaf ⟨((-2135, 6440, -4720), (-5080,
    -4865, -4340), (-6160, 1780, 5215)), 4, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0103 : BasePool := (.node gPool6p48_pool48_part_0101
    gPool6p48_pool48_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0104 : BasePool := (.leaf ⟨((4159, 1688, 6940), (6040,
    3455,
    -4460), (-3812, 7316, 505)), 3, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0105 : BasePool := (.leaf ⟨((5695, 5660, -1960), (4508,
    -5831, -3740), (-3944, 1508, -7105)), 4, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0106 : BasePool := (.node gPool6p48_pool48_part_0104
    gPool6p48_pool48_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0107 : BasePool := (.node gPool6p48_pool48_part_0103
    gPool6p48_pool48_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0108 : BasePool := (.node gPool6p48_pool48_part_0100
    gPool6p48_pool48_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0109 : BasePool := (.leaf ⟨((-6913, -4280, -1484), (1960,
    -385, -8020), (4084, -7060,
    1337)), 4, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0110 : BasePool := (.leaf ⟨((6719, 4708, 1000), (-220,
    -1415, 8140), (4808, -6644,
    -1025)), 4, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0111 : BasePool := (.node gPool6p48_pool48_part_0109
    gPool6p48_pool48_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0112 : BasePool := (.leaf ⟨((-2311, 1348, -7820), (7580,
    2785, -1760), (2348,
    -7664, -2015)), 4, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0113 : BasePool := (.leaf ⟨((-3335, 6380, -4060), (7532,
    3199, -1160), (676, -4168,
    -7105)), 4, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0114 : BasePool := (.node gPool6p48_pool48_part_0112
    gPool6p48_pool48_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0115 : BasePool := (.node gPool6p48_pool48_part_0111
    gPool6p48_pool48_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0116 : BasePool := (.leaf ⟨((-3625, -5800, 4640), (232,
    -5249, -6380),
    (7424, -2668, 2465)), 1, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0117 : BasePool := (.leaf ⟨((265, 4120, -7160), (8152,
    -1289, -440), (-1336,
    -7048, -4105)), 1, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0118 : BasePool := (.node gPool6p48_pool48_part_0116
    gPool6p48_pool48_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0119 : BasePool := (.leaf ⟨((2233, 4756, -6380), (-6844,
    -2233, -4060),
    (-4060, 6380, 3335)), 1, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0120 : BasePool := (.leaf ⟨((-6815, -4640, 580), (4640,
    -6583, 1856), (-580,
    1856, 8033)), 1, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0121 : BasePool := (.node gPool6p48_pool48_part_0119
    gPool6p48_pool48_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0122 : BasePool := (.node gPool6p48_pool48_part_0118
    gPool6p48_pool48_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0123 : BasePool := (.node gPool6p48_pool48_part_0115
    gPool6p48_pool48_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0124 : BasePool := (.node gPool6p48_pool48_part_0108
    gPool6p48_pool48_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0125 : BasePool := (.node gPool6p48_pool48_part_0093
    gPool6p48_pool48_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0126 : BasePool := (.node gPool6p48_pool48_part_0062
    gPool6p48_pool48_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0127 : BasePool := (.leaf ⟨((3667,
    7106, -2090), (-7106, 2717, -3230), (-2090, 3230, 7315)), 3, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0128 : BasePool := (.leaf ⟨((6061, 4750,
    -3002), (-1102, -3325, -7486), (-5510, 5890, -1805)), 1, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0129 : BasePool := (.node gPool6p48_pool48_part_0127
    gPool6p48_pool48_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0130 : BasePool := (.leaf ⟨((-2755,
    4826, -6118), (5510, 5795, 2090), (5510, -3382, -5149)), 1, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0131 : BasePool := (.leaf ⟨((-2755, -4826,
    6118), (-5510, 5795, 2090), (-5510, -3382, -5149)), 4, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0132 : BasePool := (.node gPool6p48_pool48_part_0130
    gPool6p48_pool48_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0133 : BasePool := (.node gPool6p48_pool48_part_0129
    gPool6p48_pool48_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0134 : BasePool := (.leaf ⟨((7175, -140, -4100), (-2140,
    -7175, -3500), (-3500, 4100, -6265)), 4, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0135 : BasePool := (.leaf ⟨((-5945, 4060, 4060), (5740,
    4345, 4060), (-140, 5740, -5945)), 1, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0136 : BasePool := (.node gPool6p48_pool48_part_0134
    gPool6p48_pool48_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0137 : BasePool := (.leaf ⟨((7105, 3740, -1960), (4060,
    -7105, 1160), (-1160, -1960, -7945)), 4, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0138 : BasePool := (.leaf ⟨((4705, 3440, -5860), (3760,
    -7255, -1240), (-5660, -1960, -5695)), 4, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0139 : BasePool := (.node gPool6p48_pool48_part_0137
    gPool6p48_pool48_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0140 : BasePool := (.node gPool6p48_pool48_part_0136
    gPool6p48_pool48_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0141 : BasePool := (.node gPool6p48_pool48_part_0133
    gPool6p48_pool48_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0142 : BasePool := (.leaf ⟨((-1145, 4340, -6940), (-860,
    6905, 4460), (8140, 1340, -505)), 4, 0, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0143 : BasePool := (.leaf ⟨((-1375, -7360, 3500), (4640,
    -3625, -5800), (6700, 1000, 4735)), 1, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0144 : BasePool := (.node gPool6p48_pool48_part_0142
    gPool6p48_pool48_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0145 : BasePool := (.leaf ⟨((-3625, 4640, -5800), (640,
    6625, 4900), (7400, 1700, -3265)), 1, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0146 : BasePool := (.leaf ⟨((-6535, -20, 5060), (-1540,
    -7865, -2020), (4820, -2540, 6215)), 3, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0147 : BasePool := (.node gPool6p48_pool48_part_0145
    gPool6p48_pool48_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0148 : BasePool := (.node gPool6p48_pool48_part_0144
    gPool6p48_pool48_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0149 : BasePool := (.leaf ⟨((-3415, 7120, -2440), (3760,
    3935, 6220), (6520, 1460, -4865)), 3, 0,
    8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0150 : BasePool := (.leaf ⟨((5855, -1040, -5740), (-3760,
    5545, -4840), (4460, 6040, 3455)), 3, 0, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0151 : BasePool := (.node gPool6p48_pool48_part_0149
    gPool6p48_pool48_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0152 : BasePool := (.leaf ⟨((-2135, -4720, -6440),
    (-6160,
    5215, -1780), (5080, 4340, -4865)), 3, 0,
    17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0153 : BasePool := (.leaf ⟨((2425, -5860, 5300), (140,
    5575,
    6100), (-7900, -1700, 1735)), 4, 0, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0154 : BasePool := (.node gPool6p48_pool48_part_0152
    gPool6p48_pool48_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0155 : BasePool := (.node gPool6p48_pool48_part_0151
    gPool6p48_pool48_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0156 : BasePool := (.node gPool6p48_pool48_part_0148
    gPool6p48_pool48_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0157 : BasePool := (.node gPool6p48_pool48_part_0141
    gPool6p48_pool48_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0158 : BasePool := (.leaf ⟨((-531, -7290, 3858), (4890,
    2835, 6030), (-6642,
    2670, 4131)), 0, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0159 : BasePool := (.leaf ⟨((4865, -3020, 5960), (-5260,
    2815, 5720), (-4120, -7160,
    -265)), 3, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0160 : BasePool := (.node gPool6p48_pool48_part_0158
    gPool6p48_pool48_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0161 : BasePool := (.leaf ⟨((-4105, 3160, 6440), (440,
    -7295, 3860), (7160, 2260,
    3455)), 3, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0162 : BasePool := (.leaf ⟨((-3415, 2440, -7120), (-6520,
    -4865, 1460), (-3760, 6220,
    3935)), 3, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0163 : BasePool := (.node gPool6p48_pool48_part_0161
    gPool6p48_pool48_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0164 : BasePool := (.node gPool6p48_pool48_part_0160
    gPool6p48_pool48_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0165 : BasePool := (.leaf ⟨((6625, 4640, -1700), (-640,
    3625, 7400), (4900,
    -5800, 3265)), 3, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0166 : BasePool := (.leaf ⟨((-1015, -8120, 1160), (-4760,
    1535, 6580), (-6680, 140,
    -4865)), 3, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0167 : BasePool := (.node gPool6p48_pool48_part_0165
    gPool6p48_pool48_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0168 : BasePool := (.leaf ⟨((7587, 666, -3210), (-3270,
    2115, -7290), (234, 7962,
    2205)), 0, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0169 : BasePool := (.leaf ⟨((1827, 1530, 7914), (-1914,
    7965, -1098), (-7830, -1590,
    2115)), 0, 3, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0170 : BasePool := (.node gPool6p48_pool48_part_0168
    gPool6p48_pool48_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0171 : BasePool := (.node gPool6p48_pool48_part_0167
    gPool6p48_pool48_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0172 : BasePool := (.node gPool6p48_pool48_part_0164
    gPool6p48_pool48_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0173 : BasePool := (.leaf ⟨((8163, -834, -990), (270,
    -5085,
    6510), (-1266, -6462, -4995)), 0, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0174 : BasePool := (.leaf ⟨((6525, 1350, -4890), (-1914,
    -6723,
    -4410), (-4698, 4614, -4995)), 0, 4, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0175 : BasePool := (.node gPool6p48_pool48_part_0173
    gPool6p48_pool48_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0176 : BasePool := (.leaf ⟨((-2115, 1590, -7830), (7290,
    3699, -1218), (3270, -7218, -2349)), 0, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0177 : BasePool := (.leaf ⟨((435, 8082, -1674), (2610,
    -1725,
    -7650), (-7830, -126, -2643)), 0, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0178 : BasePool := (.node gPool6p48_pool48_part_0176
    gPool6p48_pool48_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0179 : BasePool := (.node gPool6p48_pool48_part_0175
    gPool6p48_pool48_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0180 : BasePool := (.leaf ⟨((-5085, 270, -6510),
    (5970, 3501, -4518), (2610, -7482, -2349)), 0, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0181 : BasePool := (.leaf ⟨((1485, 3210, 7470), (4950,
    -6381, 1758), (6450, 4158, -3069)), 0, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0182 : BasePool := (.node gPool6p48_pool48_part_0180
    gPool6p48_pool48_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0183 : BasePool := (.leaf ⟨((2925, 354, -7722), (-7650,
    -1053, -2946), (-1110, 8190, -45)), 0, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0184 : BasePool := (.leaf ⟨((-435, -4698, -6786), (-3510,
    -6045, 4410), (-7470, 3114, -1677)), 0, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0185 : BasePool := (.node gPool6p48_pool48_part_0183
    gPool6p48_pool48_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0186 : BasePool := (.node gPool6p48_pool48_part_0182
    gPool6p48_pool48_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0187 : BasePool := (.node gPool6p48_pool48_part_0179
    gPool6p48_pool48_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0188 : BasePool := (.node gPool6p48_pool48_part_0172
    gPool6p48_pool48_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0189 : BasePool := (.node gPool6p48_pool48_part_0157
    gPool6p48_pool48_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0190 : BasePool := (.leaf ⟨((-1345, 1240, 8060), (-1240,
    -8105, 1040), (8060, -1040, 1505)), 3, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0191 : BasePool := (.leaf ⟨((6093, -3426, -4410), (3870,
    -2115, 6990), (-4026, -7218, 45)), 0, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0192 : BasePool := (.node gPool6p48_pool48_part_0190
    gPool6p48_pool48_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0193 : BasePool := (.leaf ⟨((-3699, 1218, -7290), (7218,
    2349, -3270), (1590, -7830, -2115)), 0, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0194 : BasePool := (.leaf ⟨((1245, -3690, 7290), (-7974,
    -2157, 270), (1782, -7074, -3885)), 0, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0195 : BasePool := (.node gPool6p48_pool48_part_0193
    gPool6p48_pool48_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0196 : BasePool := (.node gPool6p48_pool48_part_0192
    gPool6p48_pool48_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0197 : BasePool := (.leaf ⟨((1677, 6786, -4410), (7470,
    435,
    3510), (3114, -4698, -6045)), 0, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0198 : BasePool := (.leaf ⟨((-8211, 630, 702), (-630,
    915,
    -8190), (-702, -8190, -861)), 0, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0199 : BasePool := (.node gPool6p48_pool48_part_0197
    gPool6p48_pool48_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0200 : BasePool := (.leaf ⟨((1827, -1530, -7914), (1914,
    7965, -1098), (7830, -1590, 2115)), 0, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0201 : BasePool := (.leaf ⟨((4323, 3870, -5886), (6786,
    -435, 4698), (1890, -7290, -3405)), 0, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0202 : BasePool := (.node gPool6p48_pool48_part_0200
    gPool6p48_pool48_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0203 : BasePool := (.node gPool6p48_pool48_part_0199
    gPool6p48_pool48_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0204 : BasePool := (.node gPool6p48_pool48_part_0196
    gPool6p48_pool48_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0205 : BasePool := (.leaf ⟨((5619, 5670, -2142), (-5670,
    3885, -4590), (-2142, 4590, 6531)), 0, 3,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0206 : BasePool := (.leaf ⟨((-1341, -5862, 5670), (6138,
    -4509, -3210), (5370, 3690, 5085)), 0, 4, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0207 : BasePool := (.node gPool6p48_pool48_part_0205
    gPool6p48_pool48_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0208 : BasePool := (.leaf ⟨((-6525, -4950, 1110), (-1914,
    4077, 6930), (-4698, 5214, -4365)), 0, 4,
    6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0209 : BasePool := (.leaf ⟨((2115, -5970, -5310), (-7794,
    -333, -2730), (1758, 5706, -5715)), 0, 4, 17,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0210 : BasePool := (.node gPool6p48_pool48_part_0208
    gPool6p48_pool48_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0211 : BasePool := (.node gPool6p48_pool48_part_0207
    gPool6p48_pool48_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0212 : BasePool := (.leaf ⟨((4417, -1340, 6856), (6020,
    -3385, -4540), (3544, 7420, -833)),
    1, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0213 : BasePool := (.leaf ⟨((-6649, -4540, 1868), (-932,
    4255, 7024), (-4820, 5440, -3935)), 1, 2,
    2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0214 : BasePool := (.node gPool6p48_pool48_part_0212
    gPool6p48_pool48_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0215 : BasePool := (.leaf ⟨((1183, 4480, 6844), (2320,
    -6815, 4060), (7844, 1340, -2233)), 1, 2,
    10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0216 : BasePool := (.leaf ⟨((4553, -2320, -6496), (2800,
    7735, -800), (6304, -1760, 5047)), 1, 2, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0217 : BasePool := (.node gPool6p48_pool48_part_0215
    gPool6p48_pool48_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0218 : BasePool := (.node gPool6p48_pool48_part_0214
    gPool6p48_pool48_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0219 : BasePool := (.node gPool6p48_pool48_part_0211
    gPool6p48_pool48_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0220 : BasePool := (.node gPool6p48_pool48_part_0204
    gPool6p48_pool48_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0221 : BasePool := (.leaf ⟨((-7807, 1400, 2324), (-1960,
    1985, -7780),
    (-1876, -7900, -1543)), 1, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0222 : BasePool := (.leaf ⟨((-2825, -2360, -7400), (3464,
    6665, -3448),
    (6952, -4280, -1289)), 1, 2, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0223 : BasePool := (.node gPool6p48_pool48_part_0221
    gPool6p48_pool48_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0224 : BasePool := (.leaf ⟨((-2569, -3160, -7192),
    (-5992,
    -4105,
    3944), (-5080, 6440, -1015)), 1, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0225 : BasePool := (.leaf ⟨((-6017, -3080, 4756), (5240,
    -385, 6380),
    (-2156, 7660, 2233)), 1, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0226 : BasePool := (.node gPool6p48_pool48_part_0224
    gPool6p48_pool48_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0227 : BasePool := (.node gPool6p48_pool48_part_0223
    gPool6p48_pool48_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0228 : BasePool := (.leaf ⟨((6599, -1540, -4732), (868,
    8095,
    -1424), (4900, 640, 6625)), 1, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0229 : BasePool := (.leaf ⟨((-2615, -7760, 1120), (-7504,
    2135, -2728),
    (2272, -1880, -7721)), 1, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0230 : BasePool := (.node gPool6p48_pool48_part_0228
    gPool6p48_pool48_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0231 : BasePool := (.leaf ⟨((-5033, 5800, -3056), (5080,
    1015,
    -6440), (-4144, -5800, -4183)), 1, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0232 : BasePool := (.leaf ⟨((-1799, -3500, -7268),
    (-7732,
    -1375,
    2576), (-2300, 7360, -2975)), 1, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0233 : BasePool := (.node gPool6p48_pool48_part_0231
    gPool6p48_pool48_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0234 : BasePool := (.node gPool6p48_pool48_part_0230
    gPool6p48_pool48_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0235 : BasePool := (.node gPool6p48_pool48_part_0227
    gPool6p48_pool48_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0236 : BasePool := (.leaf ⟨((-5191, -4060,
    4988), (-3812, 7105, 1816), (-5180, -1160, -6335)), 1, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0237 : BasePool := (.leaf ⟨((-7615, -3160,
    -580), (2824, -7295, 2668), (-1532, 2260, 7801)), 1, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0238 : BasePool := (.node gPool6p48_pool48_part_0236
    gPool6p48_pool48_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0239 : BasePool := (.leaf ⟨((1537, -116,
    -8120), (116, -8263, 140), (-8120, -140, -1535)), 1, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0240 : BasePool := (.leaf ⟨((-4735, 680, 6740),
    (-6712, 641, -4780), (-916, -8212, 185)), 1, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0241 : BasePool := (.node gPool6p48_pool48_part_0239
    gPool6p48_pool48_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0242 : BasePool := (.node gPool6p48_pool48_part_0238
    gPool6p48_pool48_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0243 : BasePool := (.leaf ⟨((-2143,
    -4876, 6320), (-6124, -3193, -4540), (5120, -5860, -2785)), 1, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0244 : BasePool := (.leaf ⟨((5369,
    -892, -6220), (1540, -7745, 2440), (-6092, -2744, -4865)), 1, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0245 : BasePool := (.node gPool6p48_pool48_part_0243
    gPool6p48_pool48_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0246 : BasePool := (.leaf ⟨((-263, -116, 8260), (8116,
    1537,
    280), (-1540, 8120, 65)), 1, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0247 : BasePool := (.leaf ⟨((-6217,
    1856, 5120), (-1856, 6583, -4640), (-5120, -4640, -4535)), 1, 4, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0248 : BasePool := (.node gPool6p48_pool48_part_0246
    gPool6p48_pool48_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0249 : BasePool := (.node gPool6p48_pool48_part_0245
    gPool6p48_pool48_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0250 : BasePool := (.node gPool6p48_pool48_part_0242
    gPool6p48_pool48_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0251 : BasePool := (.node gPool6p48_pool48_part_0235
    gPool6p48_pool48_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0252 : BasePool := (.node gPool6p48_pool48_part_0220
    gPool6p48_pool48_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0253 : BasePool := (.node gPool6p48_pool48_part_0189
    gPool6p48_pool48_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0254 : BasePool := (.node gPool6p48_pool48_part_0126
    gPool6p48_pool48_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0255 : BasePool := (.leaf ⟨((-7615, 2360, 2180), (2920,
    7423, 2164), (-1340,
    2764, -7673)), 1, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0256 : BasePool := (.leaf ⟨((-6815, -2780, 3760), (-580,
    7097, 4196), (-4640, 3196,
    -6047)), 1, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0257 : BasePool := (.node gPool6p48_pool48_part_0255
    gPool6p48_pool48_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0258 : BasePool := (.leaf ⟨((-575, 4252, -7064), (-7900,
    -2311, -748), (-2360,
    6700, 4225)), 1, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0259 : BasePool := (.leaf ⟨((-8095, 1124, 1232), (1540,
    2695, 7660), (640, 7732,
    -2849)), 1, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0260 : BasePool := (.node gPool6p48_pool48_part_0258
    gPool6p48_pool48_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0261 : BasePool := (.node gPool6p48_pool48_part_0257
    gPool6p48_pool48_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0262 : BasePool := (.leaf ⟨((4865, 1460, -6520), (-1780,
    8057, 476),
    (6440, 1124, 5057)), 1, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0263 : BasePool := (.leaf ⟨((-1015, 3944, -7192), (-4760,
    -6185, -2720),
    (-6680, 3808, 3031)), 1, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0264 : BasePool := (.node gPool6p48_pool48_part_0262
    gPool6p48_pool48_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0265 : BasePool := (.leaf ⟨((-6335, 3448, 4036), (5080,
    5761, 3052),
    (-1540, 4820, -6535)), 1, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0266 : BasePool := (.leaf ⟨((-1735, -6100, 5300), (5300,
    3233, 5456),
    (-6100, 4544, 3233)), 1, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0267 : BasePool := (.node gPool6p48_pool48_part_0265
    gPool6p48_pool48_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0268 : BasePool := (.node gPool6p48_pool48_part_0264
    gPool6p48_pool48_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0269 : BasePool := (.node gPool6p48_pool48_part_0261
    gPool6p48_pool48_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0270 : BasePool := (.leaf ⟨((7295, 1964, -3352),
    (2260, 3655, 7060), (3160, -7148, 2689)), 1, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0271 : BasePool := (.leaf ⟨((385, 1960, 8020), (-4280,
    6913, -1484), (-7060, -4084, 1337)), 1, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0272 : BasePool := (.node gPool6p48_pool48_part_0270
    gPool6p48_pool48_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0273 : BasePool := (.leaf ⟨((-1, 7732, -2920),
    (-8140, 505, 1340), (1432, 2876, 7615)), 3, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0274 : BasePool := (.leaf ⟨((-287, -6016, -5660), (-16,
    -5663, 6020), (-8260, 220, 185)), 3, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0275 : BasePool := (.node gPool6p48_pool48_part_0273
    gPool6p48_pool48_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0276 : BasePool := (.node gPool6p48_pool48_part_0272
    gPool6p48_pool48_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0277 : BasePool := (.leaf ⟨((-3913, 16, 7280),
    (6416, 3913, 3440), (-3440, 7280, -1865)), 3, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0278 : BasePool := (.leaf ⟨((6599, 4732, -1540), (-4900,
    6625, -640), (868, 1424, 8095)), 3, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0279 : BasePool := (.node gPool6p48_pool48_part_0277
    gPool6p48_pool48_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0280 : BasePool := (.leaf ⟨((-5033, 3056, 5800), (4144,
    -4183, 5800), (5080, 6440, 1015)), 3, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0281 : BasePool := (.leaf ⟨((7361, -1700, -3352), (-3548,
    -5575,
    -4964), (-1240, 5860, -5695)), 3, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0282 : BasePool := (.node gPool6p48_pool48_part_0280
    gPool6p48_pool48_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0283 : BasePool := (.node gPool6p48_pool48_part_0279
    gPool6p48_pool48_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0284 : BasePool := (.node gPool6p48_pool48_part_0276
    gPool6p48_pool48_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0285 : BasePool := (.node gPool6p48_pool48_part_0269
    gPool6p48_pool48_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0286 : BasePool := (.leaf ⟨((1889,
    7120, -3748), (-7648, 2785, 1436), (2500, 3140, 7225)), 3, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0287 : BasePool := (.leaf ⟨((673, 6740,
    -4736), (-8140, -185, -1420), (-1264, 4780, 6623)), 3, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0288 : BasePool := (.node gPool6p48_pool48_part_0286
    gPool6p48_pool48_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0289 : BasePool := (.leaf ⟨((1537,
    -280, 8116), (8120, -65, -1540), (116, 8260, 263)), 3, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0290 : BasePool := (.leaf ⟨((-4735, -2540,
    -6280), (-2836, -6215, 4652), (-6152, 4820, 2689)), 3, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0291 : BasePool := (.node gPool6p48_pool48_part_0289
    gPool6p48_pool48_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0292 : BasePool := (.node gPool6p48_pool48_part_0288
    gPool6p48_pool48_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0293 : BasePool := (.leaf ⟨((4417, 4100, 5656), (-5380,
    6265, -340), (-4456, -3500, 6017)), 3, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0294 : BasePool := (.leaf ⟨((-1601, -1960, -7868), (5432,
    5695, -2524), (6020, -5660, 185)), 3, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0295 : BasePool := (.node gPool6p48_pool48_part_0293
    gPool6p48_pool48_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0296 : BasePool := (.leaf ⟨((-5249, -6040, 2068), (232,
    2495, 7876), (-6380, 5060, -1415)), 3, 2, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0297 : BasePool := (.leaf ⟨((1697, -4820, -6496), (-3020,
    -6535, 4060), (-7504, 1540, -3103)), 3, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0298 : BasePool := (.node gPool6p48_pool48_part_0296
    gPool6p48_pool48_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0299 : BasePool := (.node gPool6p48_pool48_part_0295
    gPool6p48_pool48_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0300 : BasePool := (.node gPool6p48_pool48_part_0292
    gPool6p48_pool48_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0301 : BasePool := (.leaf ⟨((1961, 5800, 5552), (4952,
    3625,
    -5536), (-6320, 4640, -2615)), 3, 3,
    5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0302 : BasePool := (.leaf ⟨((4031, 4540, -5608), (4292,
    3655, 6044), (5800, -5860, -575)), 3, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0303 : BasePool := (.node gPool6p48_pool48_part_0301
    gPool6p48_pool48_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0304 : BasePool := (.leaf ⟨((2425, 140, 7900), (7756,
    1535,
    -2408), (-1508, 8120, 319)), 3, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0305 : BasePool := (.leaf ⟨((-6697, -4760, 896), (4760,
    -6185, 2720), (-896, 2720, 7753)), 3, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0306 : BasePool := (.node gPool6p48_pool48_part_0304
    gPool6p48_pool48_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0307 : BasePool := (.node gPool6p48_pool48_part_0303
    gPool6p48_pool48_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0308 : BasePool := (.leaf ⟨((5249, -2360, -5932), (232,
    7745, -2876), (6380, 1660, 4985)), 3, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0309 : BasePool := (.leaf ⟨((-1535, 140, -8120), (-7756,
    2425, 1508), (2408, 7900, -319)), 3, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0310 : BasePool := (.node gPool6p48_pool48_part_0308
    gPool6p48_pool48_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0311 : BasePool := (.leaf ⟨((-6815, -4540, 1120), (3364,
    -3385, 6748), (-3248, 6020, 4639)), 3, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0312 : BasePool := (.leaf ⟨((4343, -1880, 6776), (-6440,
    2135, 4720), (-2824, -7760, -343)), 3, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0313 : BasePool := (.node gPool6p48_pool48_part_0311
    gPool6p48_pool48_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0314 : BasePool := (.node gPool6p48_pool48_part_0310
    gPool6p48_pool48_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0315 : BasePool := (.node gPool6p48_pool48_part_0307
    gPool6p48_pool48_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0316 : BasePool := (.node gPool6p48_pool48_part_0300
    gPool6p48_pool48_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0317 : BasePool := (.node gPool6p48_pool48_part_0285
    gPool6p48_pool48_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0318 : BasePool := (.leaf ⟨((-5191, 4060, 4988), (3812,
    7105, -1816), (-5180,
    1160, -6335)), 3, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0319 : BasePool := (.leaf ⟨((-1015, -1160, 8120), (7816,
    2345, 1312), (-2488, 7840,
    809)), 3, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0320 : BasePool := (.node gPool6p48_pool48_part_0318
    gPool6p48_pool48_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0321 : BasePool := (.leaf ⟨((5545, -3760, 4840), (5456,
    55,
    -6208), (2792, 7360,
    2519)), 3, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0322 : BasePool := (.leaf ⟨((3871, -5572, -4720), (6940,
    1145, 4340), (-2272, -5996,
    5215)), 4, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0323 : BasePool := (.node gPool6p48_pool48_part_0321
    gPool6p48_pool48_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0324 : BasePool := (.node gPool6p48_pool48_part_0320
    gPool6p48_pool48_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0325 : BasePool := (.leaf ⟨((385, 4280, -7060), (-8248,
    511,
    -140), (364,
    7052, 4295)), 4, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0326 : BasePool := (.leaf ⟨((-6713, 116, 4820), (3316,
    -5887, 4760), (3500, 5800,
    4735)), 4, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0327 : BasePool := (.node gPool6p48_pool48_part_0325
    gPool6p48_pool48_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0328 : BasePool := (.leaf ⟨((377, -5564, 6100), (3364,
    -5473, -5200), (7540, 2720,
    2015)), 4, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0329 : BasePool := (.leaf ⟨((6049, 5132, -2320), (-20,
    -3385, -7540), (-5632, 5524,
    -2465)), 4, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0330 : BasePool := (.node gPool6p48_pool48_part_0328
    gPool6p48_pool48_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0331 : BasePool := (.node gPool6p48_pool48_part_0327
    gPool6p48_pool48_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0332 : BasePool := (.node gPool6p48_pool48_part_0324
    gPool6p48_pool48_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0333 : BasePool := (.leaf ⟨((5825, 5800, -860), (-4808,
    4031,
    -5380), (-3356, 4292, 6215)), 4, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0334 : BasePool := (.leaf ⟨((-5761, 3052, 5080), (-4820,
    -6535,
    -1540), (3448, -4036, 6335)), 4, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0335 : BasePool := (.node gPool6p48_pool48_part_0333
    gPool6p48_pool48_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0336 : BasePool := (.leaf ⟨((-2593, -6224, 4780), (2176,
    -5407, -5860), (7540, -580, 3335)), 4, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0337 : BasePool := (.leaf ⟨((-2495, 6440, -4540), (7672,
    3071,
    140), (1796, -4172, -6905)), 4, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0338 : BasePool := (.node gPool6p48_pool48_part_0336
    gPool6p48_pool48_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0339 : BasePool := (.node gPool6p48_pool48_part_0335
    gPool6p48_pool48_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0340 : BasePool := (.leaf ⟨((-1705, 6160, -5240),
    (3472, -4279, -6160), (-7304, -3472, -1705)), 4, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0341 : BasePool := (.leaf ⟨((2519, -7808, 1000),
    (-3200, -1975, -7360), (7192, 1856, -3625)), 4, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0342 : BasePool := (.node gPool6p48_pool48_part_0340
    gPool6p48_pool48_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0343 : BasePool := (.leaf ⟨((-599, -232,
    8240), (7400, 3625, 640), (-3632, 7424, -55)), 4, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0344 : BasePool := (.leaf ⟨((-5887, -116, 5800),
    (-3316, -6713, -3500), (4760, -4820, 4735)), 4, 1, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0345 : BasePool := (.node gPool6p48_pool48_part_0343
    gPool6p48_pool48_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0346 : BasePool := (.node gPool6p48_pool48_part_0342
    gPool6p48_pool48_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0347 : BasePool := (.node gPool6p48_pool48_part_0339
    gPool6p48_pool48_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0348 : BasePool := (.node gPool6p48_pool48_part_0332
    gPool6p48_pool48_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0349 : BasePool := (.leaf ⟨((-7511, 1400, 3152), (-2552,
    2825, -7336), (-2320, -7640, -2135)), 4, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0350 : BasePool := (.leaf ⟨((-7361, -220, 3752), (3748,
    185,
    7364), (-280, 8260, -65)), 4, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0351 : BasePool := (.node gPool6p48_pool48_part_0349
    gPool6p48_pool48_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0352 : BasePool := (.leaf ⟨((-5279, 5120, -3772), (-6128,
    -2785, 4796), (1700, 5860, 5575)), 4, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0353 : BasePool := (.leaf ⟨((-1799, 3500, 7268), (7732,
    -1375, 2576), (2300, 7360, -2975)), 4, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0354 : BasePool := (.node gPool6p48_pool48_part_0352
    gPool6p48_pool48_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0355 : BasePool := (.node gPool6p48_pool48_part_0351
    gPool6p48_pool48_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0356 : BasePool := (.leaf ⟨((-3625, 640, -7400), (-1856,
    7895, 1592), (7192, 2360, -3319)), 4, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0357 : BasePool := (.leaf ⟨((5695, -1960, 5660), (-3944,
    -7105, 1508), (4508, -3740, -5831)), 4, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0358 : BasePool := (.node gPool6p48_pool48_part_0356
    gPool6p48_pool48_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0359 : BasePool := (.leaf ⟨((-1535, 4760, -6580), (-4984,
    4735, 4588), (6412, 4820, 1991)), 4, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0360 : BasePool := (.leaf ⟨((7337, 3760, -584), (2320,
    -3415, 7160), (3016, -6520, -4087)), 4, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0361 : BasePool := (.node gPool6p48_pool48_part_0359
    gPool6p48_pool48_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0362 : BasePool := (.node gPool6p48_pool48_part_0358
    gPool6p48_pool48_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0363 : BasePool := (.node gPool6p48_pool48_part_0355
    gPool6p48_pool48_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0364 : BasePool := (.leaf ⟨((-8201, -1000, -232), (-232,
    3625, -7424), (1000, -7360,
    -3625)), 4, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0365 : BasePool := (.leaf ⟨((1289, 4120, 7048), (-8152,
    265,
    1336), (440, -7160, 4105)), 4,
    3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0366 : BasePool := (.node gPool6p48_pool48_part_0364
    gPool6p48_pool48_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0367 : BasePool := (.leaf ⟨((4609, -2440, -6412), (88,
    7745,
    -2884), (6860, 1540, 4345)), 4,
    3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0368 : BasePool := (.leaf ⟨((263, -1700, -8084), (-7580,
    -3265, 440), (-3284, 7400, -1663)), 4, 3, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0369 : BasePool := (.node gPool6p48_pool48_part_0367
    gPool6p48_pool48_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0370 : BasePool := (.node gPool6p48_pool48_part_0366
    gPool6p48_pool48_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0371 : BasePool := (.leaf ⟨((-7295, 440, 3860), (-3704,
    -3265, -6628), (1172, -7580, 3079)),
    4, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0372 : BasePool := (.leaf ⟨((-4031, -580, -7192), (7108,
    -1735, -3844), (-1240, -8060, 1345)), 4,
    3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0373 : BasePool := (.node gPool6p48_pool48_part_0371
    gPool6p48_pool48_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0374 : BasePool := (.leaf ⟨((2849, 7660, -1232), (-7732,
    2695, -1124), (-640, 1540, 8095)),
    4, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0375 : BasePool := (.leaf ⟨((2297, -1460, 7804), (6740,
    -3935, -2720), (4196, 7120, 97)), 4, 3,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0376 : BasePool := (.node gPool6p48_pool48_part_0374
    gPool6p48_pool48_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0377 : BasePool := (.node gPool6p48_pool48_part_0373
    gPool6p48_pool48_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0378 : BasePool := (.node gPool6p48_pool48_part_0370
    gPool6p48_pool48_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0379 : BasePool := (.node gPool6p48_pool48_part_0363
    gPool6p48_pool48_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0380 : BasePool := (.node gPool6p48_pool48_part_0348
    gPool6p48_pool48_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0381 : BasePool := (.node gPool6p48_pool48_part_0317
    gPool6p48_pool48_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0382 : BasePool := (.leaf ⟨((5033, 1960, 6256), (3160,
    6185, -4480), (-5744, 5120, 3017)), 4, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0383 : BasePool := (.leaf ⟨((-2687, 2516, 7400), (-2516,
    -7687, 1700), (7400, -1700, 3265)), 4, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0384 : BasePool := (.node gPool6p48_pool48_part_0382
    gPool6p48_pool48_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0385 : BasePool := (.leaf ⟨((-2495, 5060, -6040), (2428,
    6521, 4460), (7496, -428, -3455)), 4, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0386 : BasePool := (.leaf ⟨((2519, -7592, 2080), (-5720,
    -265,
    5960), (-5408, -3256, -5335)), 4, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0387 : BasePool := (.node gPool6p48_pool48_part_0385
    gPool6p48_pool48_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0388 : BasePool := (.node gPool6p48_pool48_part_0384
    gPool6p48_pool48_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0389 : BasePool := (.leaf ⟨((-7511, -1552, 3080),
    (2320, -7735, 1760), (2552, 2464, 7465)), 4, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0390 : BasePool := (.leaf ⟨((319, 1508, 8120), (7900,
    -2425, 140), (2408, 7756, -1535)), 4, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0391 : BasePool := (.node gPool6p48_pool48_part_0389
    gPool6p48_pool48_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0392 : BasePool := (.leaf ⟨((1193, 976, -8120), (8176,
    -343, 1160), (-200, -8200, -1015)), 4, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0393 : BasePool := (.leaf ⟨((1289, 3448, -7400), (4280,
    -6665,
    -2360), (-6952, -3464, -2825)), 4, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0394 : BasePool := (.node gPool6p48_pool48_part_0392
    gPool6p48_pool48_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0395 : BasePool := (.node gPool6p48_pool48_part_0391
    gPool6p48_pool48_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0396 : BasePool := (.node gPool6p48_pool48_part_0388
    gPool6p48_pool48_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0397 : BasePool := (.leaf ⟨((4087, 584,
    7160), (-3016, -7337, 2320), (6520, -3760, -3415)), 4, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0398 : BasePool := (.leaf ⟨((3961, 3452,
    6380), (-1700, -6625, 4640), (7052, -3536, -2465)), 4, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0399 : BasePool := (.node gPool6p48_pool48_part_0397
    gPool6p48_pool48_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0400 : BasePool := (.leaf ⟨((5831,
    -4508, -3740), (-5660, -5695, -1960), (-1508, 3944, -7105)), 4, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0401 : BasePool := (.leaf ⟨((2297,
    7804, -1460), (-4196, -97, -7120), (-6740, 2720, 3935)), 4, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0402 : BasePool := (.node gPool6p48_pool48_part_0400
    gPool6p48_pool48_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0403 : BasePool := (.node gPool6p48_pool48_part_0399
    gPool6p48_pool48_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0404 : BasePool := (.leaf ⟨((-5855, -3760, 4460), (-3968,
    7199, 860), (-4276, -1532, -6905)), 4, 4, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0405 : BasePool := (.leaf ⟨((-2233, -956, 7900), (-6844,
    4417, -1400), (-4060, -6920, -1985)), 4, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0406 : BasePool := (.node gPool6p48_pool48_part_0404
    gPool6p48_pool48_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0407 : BasePool := (.leaf ⟨((4025, 7084, -1388), (3860,
    -3455, -6440), (-6100, 2488, -4991)), 4, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0408 : BasePool := (.leaf ⟨((1985, -3620, -7160), (-3100,
    6457, -4124), (7400, 3676, 193)), 4, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0409 : BasePool := (.node gPool6p48_pool48_part_0407
    gPool6p48_pool48_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0410 : BasePool := (.node gPool6p48_pool48_part_0406
    gPool6p48_pool48_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0411 : BasePool := (.node gPool6p48_pool48_part_0403
    gPool6p48_pool48_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0412 : BasePool := (.node gPool6p48_pool48_part_0396
    gPool6p48_pool48_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0413 : BasePool := (.leaf ⟨((575, -4232, -7076), (5800,
    5249, -2668), (5860, -4780,
    3335)), 4, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0414 : BasePool := (.leaf ⟨((-3455, 56, 7508), (4840,
    6335,
    2180), (-5740, 5308, -2681)), 4,
    5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0415 : BasePool := (.node gPool6p48_pool48_part_0413
    gPool6p48_pool48_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0416 : BasePool := (.leaf ⟨((-575, -2104, -7972), (2360,
    7615, -2180), (7900, -2428, 71)), 4,
    5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0417 : BasePool := (.leaf ⟨((2135, 7336, -3152), (-7640,
    2825, 1400), (2320, 2552, 7511)), 4, 5, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0418 : BasePool := (.node gPool6p48_pool48_part_0416
    gPool6p48_pool48_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0419 : BasePool := (.node gPool6p48_pool48_part_0415
    gPool6p48_pool48_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0420 : BasePool := (.leaf ⟨((2335, -7708, 1856), (6980,
    1081, -4292), (3760, 2780, 6815)), 4,
    5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0421 : BasePool := (.leaf ⟨((-7745, 2696, 1028), (2360,
    4225, 6700), (1660, 6572, -4729)), 4, 5, 11,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0422 : BasePool := (.node gPool6p48_pool48_part_0420
    gPool6p48_pool48_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0423 : BasePool := (.leaf ⟨((5215, 1172, -6304), (1780,
    -8071, -28), (-6160, -1340, -5345)), 4, 5,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0424 : BasePool := (.leaf ⟨((-1985, -7900, 1400), (4060,
    -2233, -6844), (6920, -956, 4417)), 4, 5, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0425 : BasePool := (.node gPool6p48_pool48_part_0423
    gPool6p48_pool48_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0426 : BasePool := (.node gPool6p48_pool48_part_0422
    gPool6p48_pool48_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0427 : BasePool := (.node gPool6p48_pool48_part_0419
    gPool6p48_pool48_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0428 : BasePool := (.leaf ⟨((-3335, 2948, -6964), (-580,
    7489, 3448), (7540, 1880,
    -2815)), 4, 6, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0429 : BasePool := (.leaf ⟨((4255, 1628, 6896), (5060,
    -6329, -1628), (4960, 5060,
    -4255)), 4, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0430 : BasePool := (.node gPool6p48_pool48_part_0428
    gPool6p48_pool48_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0431 : BasePool := (.leaf ⟨((-3335, 7076, -2668), (-5860,
    -575, 5800), (4780, 4232,
    5249)), 4, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0432 : BasePool := (.leaf ⟨((5335, -3256, 5408), (-5960,
    -265, 5720), (-2080, -7592,
    -2519)), 4, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0433 : BasePool := (.node gPool6p48_pool48_part_0431
    gPool6p48_pool48_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0434 : BasePool := (.node gPool6p48_pool48_part_0430
    gPool6p48_pool48_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0435 : BasePool := (.leaf ⟨((-6335, -4648, 2564), (-4280,
    2111, -6748),
    (3140, -6500, -4025)), 4, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0436 : BasePool := (.leaf ⟨((-5795, 5510, -2090), (-190,
    2755, 7790), (5890,
    5510, -1805)), 3, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0437 : BasePool := (.node gPool6p48_pool48_part_0435
    gPool6p48_pool48_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0438 : BasePool := (.leaf ⟨((5945, 4060, -4060), (-812,
    -5191, -6380),
    (-5684, 4988, -3335)), 3, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0439 : BasePool := (.leaf ⟨((-1537, 5800, -5684), (8120,
    1015, -1160),
    (-116, -5800, -5887)), 4, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0440 : BasePool := (.node gPool6p48_pool48_part_0438
    gPool6p48_pool48_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0441 : BasePool := (.node gPool6p48_pool48_part_0437
    gPool6p48_pool48_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0442 : BasePool := (.node gPool6p48_pool48_part_0434
    gPool6p48_pool48_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0443 : BasePool := (.node gPool6p48_pool48_part_0427
    gPool6p48_pool48_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0444 : BasePool := (.node gPool6p48_pool48_part_0412
    gPool6p48_pool48_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0445 : BasePool := (.leaf ⟨((-3745,
    340, 7360), (7340, -545, 3760), (640, 8240, -55)), 4, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0446 : BasePool := (.leaf ⟨((-5215, -640, 6380),
    (5120, 4535, 4640), (-3860, 6880, -2465)), 1, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0447 : BasePool := (.node gPool6p48_pool48_part_0445
    gPool6p48_pool48_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0448 : BasePool := (.leaf ⟨((4995, -2190,
    -6210), (6066, 4563, 3270), (2562, -6534, 4365)), 0, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0449 : BasePool := (.leaf ⟨((-3501, 5970,
    -4518), (270, 5085, 6510), (7482, 2610, -2349)), 0, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0450 : BasePool := (.node gPool6p48_pool48_part_0448
    gPool6p48_pool48_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0451 : BasePool := (.node gPool6p48_pool48_part_0447
    gPool6p48_pool48_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0452 : BasePool := (.leaf ⟨((-7875,
    -1110, 2250), (-522, -6525, -5046), (2454, -4950, 6147)), 0, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0453 : BasePool := (.leaf ⟨((5085, -3690,
    5370), (-6342, -4365, 3006), (1494, -5970, -5517)), 0, 3, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0454 : BasePool := (.node gPool6p48_pool48_part_0452
    gPool6p48_pool48_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0455 : BasePool := (.leaf ⟨((6525, 2610,
    4350), (3102, 3555, -6786), (-4014, 6990, 1827)), 0, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0456 : BasePool := (.leaf ⟨((-1865, 3440, -7280),
    (-7120, 2785, 3140), (3760, 6980, 2335)), 3, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0457 : BasePool := (.node gPool6p48_pool48_part_0455
    gPool6p48_pool48_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0458 : BasePool := (.node gPool6p48_pool48_part_0454
    gPool6p48_pool48_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0459 : BasePool := (.node gPool6p48_pool48_part_0451
    gPool6p48_pool48_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0460 : BasePool := (.leaf ⟨((-861, 2502, 7830), (3798,
    -6861, 2610), (7290, 3870, -435)), 0, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0461 : BasePool := (.leaf ⟨((-3,
    -5454, 6210), (-1890, -6045, -5310), (8046, -1422, -1245)), 0, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0462 : BasePool := (.node gPool6p48_pool48_part_0460
    gPool6p48_pool48_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0463 : BasePool := (.leaf ⟨((531, 3858, -7290), (-6642,
    -4131, -2670), (-4890, 6030, 2835)), 0, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0464 : BasePool := (.leaf ⟨((-4995, 2190, 6210), (4158,
    -4995, 5106), (5106, 6210, 1917)), 0, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0465 : BasePool := (.node gPool6p48_pool48_part_0463
    gPool6p48_pool48_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0466 : BasePool := (.node gPool6p48_pool48_part_0462
    gPool6p48_pool48_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0467 : BasePool := (.leaf ⟨((-6579, -4878, -1110), (3378,
    -2979, -6930), (3690, -5970, 4365)), 0, 4, 7,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0468 : BasePool := (.leaf ⟨((1725, -4950, -6390), (7686,
    3027, -270), (2502, -5886, 5235)), 0, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0469 : BasePool := (.node gPool6p48_pool48_part_0467
    gPool6p48_pool48_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0470 : BasePool := (.leaf ⟨((7965, -1098, -1914), (1590,
    -2115, 7830), (-1530, -7914, -1827)), 0, 5, 2,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0471 : BasePool := (.leaf ⟨((-7725, 2862, 666), (1890,
    3405,
    7290), (2250, 6966, -3837)), 0, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0472 : BasePool := (.node gPool6p48_pool48_part_0470
    gPool6p48_pool48_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0473 : BasePool := (.node gPool6p48_pool48_part_0469
    gPool6p48_pool48_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0474 : BasePool := (.node gPool6p48_pool48_part_0466
    gPool6p48_pool48_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0475 : BasePool := (.node gPool6p48_pool48_part_0459
    gPool6p48_pool48_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0476 : BasePool := (.leaf ⟨((-4865, 1780, -6440), (-1460,
    -8057, -1124), (-6520, 476,
    5057)), 1, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0477 : BasePool := (.leaf ⟨((-6215, 2020, -5060), (-5380,
    -3487, 5216), (-860, 7216, 3937)),
    1, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0478 : BasePool := (.node gPool6p48_pool48_part_0476
    gPool6p48_pool48_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0479 : BasePool := (.leaf ⟨((3487, 5216, 5380), (-7216,
    3937, 860), (-2020, -5060, 6215)),
    3, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0480 : BasePool := (.leaf ⟨((5945, -140, -5740), (-812,
    8159, -1040), (5684, 1312, 5855)), 3, 1, 3,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0481 : BasePool := (.node gPool6p48_pool48_part_0479
    gPool6p48_pool48_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0482 : BasePool := (.node gPool6p48_pool48_part_0478
    gPool6p48_pool48_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0483 : BasePool := (.leaf ⟨((8063, 1684, 680), (1516,
    -4537,
    -6740), (-1000, 6700, -4735)),
    3, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0484 : BasePool := (.leaf ⟨((7361, 3748, -280), (220,
    185,
    8260), (3752, -7364, 65)), 3, 1, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0485 : BasePool := (.node gPool6p48_pool48_part_0483
    gPool6p48_pool48_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0486 : BasePool := (.leaf ⟨((4255, -4540, 5440), (-7004,
    -3655, 2428), (1072, -5860, -5729)), 3, 2,
    7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0487 : BasePool := (.leaf ⟨((8135, 340, -1420), (-1396,
    -545, -8128), (-428, 8240, -479)), 3, 2, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0488 : BasePool := (.node gPool6p48_pool48_part_0486
    gPool6p48_pool48_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0489 : BasePool := (.node gPool6p48_pool48_part_0485
    gPool6p48_pool48_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0490 : BasePool := (.node gPool6p48_pool48_part_0482
    gPool6p48_pool48_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0491 : BasePool := (.leaf ⟨((-7225, -3140, -2500),
    (-1436,
    -2785, 7648), (-3748,
    7120, 1889)), 3, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0492 : BasePool := (.leaf ⟨((3625, 4640, 5800), (3616,
    4535,
    -5888), (-6488, 5120,
    -41)), 3, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0493 : BasePool := (.node gPool6p48_pool48_part_0491
    gPool6p48_pool48_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0494 : BasePool := (.leaf ⟨((-6665, 4280, 2360), (3448,
    1289, 7400), (3464, 6952,
    -2825)), 4, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0495 : BasePool := (.leaf ⟨((2825, -1400, -7640), (6328,
    5129, 1400), (4504, -6328, 2825)),
    4, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0496 : BasePool := (.node gPool6p48_pool48_part_0494
    gPool6p48_pool48_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0497 : BasePool := (.node gPool6p48_pool48_part_0493
    gPool6p48_pool48_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0498 : BasePool := (.leaf ⟨((4345, 6860, -1540), (4564,
    -1375, 6752), (5348, -4400,
    -4511)), 4, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0499 : BasePool := (.leaf ⟨((287, 8260, 16), (5660, -185,
    -6020), (-6016, 220, -5663)),
    4, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0500 : BasePool := (.node gPool6p48_pool48_part_0498
    gPool6p48_pool48_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0501 : BasePool := (.leaf ⟨((-8023, -440, 1936), (-440,
    -7465, -3520), (1936, -3520,
    7223)), 4, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0502 : BasePool := (.leaf ⟨((-2593, -3500, 7024), (-5260,
    6265, 1180), (-5824, -4100,
    -4193)), 4, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0503 : BasePool := (.node gPool6p48_pool48_part_0501
    gPool6p48_pool48_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0504 : BasePool := (.node gPool6p48_pool48_part_0500
    gPool6p48_pool48_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0505 : BasePool := (.node gPool6p48_pool48_part_0497
    gPool6p48_pool48_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0506 : BasePool := (.node gPool6p48_pool48_part_0490
    gPool6p48_pool48_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0507 : BasePool := (.node gPool6p48_pool48_part_0475
    gPool6p48_pool48_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0508 : BasePool := (.node gPool6p48_pool48_part_0444
    gPool6p48_pool48_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0509 : BasePool := (.node gPool6p48_pool48_part_0381
    gPool6p48_pool48_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p48_pool48_part_0510 : BasePool := (.node gPool6p48_pool48_part_0254
    gPool6p48_pool48_part_0509)

/-- Generated certificate root. -/
noncomputable def pool48 : BasePool := gPool6p48_pool48_part_0510

theorem pool48_ok : poolValid 19 29 dirs19 dirs29 pool48 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
