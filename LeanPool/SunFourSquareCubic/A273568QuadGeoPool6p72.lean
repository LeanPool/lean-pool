/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p72 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool72` for the quad geo pool6p72 case. -/
noncomputable abbrev gPool6p72_pool72_part_0000 : BasePool := (.leaf ⟨((1505, 8060, 1040), (-5668,
    1799, -5740), (-5824, 332, 5855)), 1, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0001 : BasePool := (.leaf ⟨((4255, 4960, -5060), (-368,
    6049,
    5620), (7076, -2668, 3335)), 1, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0002 : BasePool := (.node gPool6p72_pool72_part_0000
    gPool6p72_pool72_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0003 : BasePool := (.leaf ⟨((385, 3080, 7660), (5240,
    -6017,
    2156), (6380, 4756, -2233)), 3, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0004 : BasePool := (.leaf ⟨((-7511, 3152, 1400), (-2320,
    -2135,
    -7640), (-2552, -7336, 2825)), 4, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0005 : BasePool := (.node gPool6p72_pool72_part_0003
    gPool6p72_pool72_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0006 : BasePool := (.node gPool6p72_pool72_part_0002
    gPool6p72_pool72_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0007 : BasePool := (.leaf ⟨((-3507, 6174, 4230),
    (6930, 915, 4410), (2826, 5418, -5565)), 0, 1, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0008 : BasePool := (.leaf ⟨((-1683, -4806, -6510),
    (-8070, 1485, 990), (594, 6558, -4995)), 0, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0009 : BasePool := (.node gPool6p72_pool72_part_0007
    gPool6p72_pool72_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0010 : BasePool := (.leaf ⟨((-1505, -1040,
    -8060), (-7072, -3871, 1820), (-4004, 7228, -185)), 1, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0011 : BasePool := (.leaf ⟨((-575, 8200, -860),
    (1208, -769, -8140), (-8156, -692, -1145)), 1, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0012 : BasePool := (.node gPool6p72_pool72_part_0010
    gPool6p72_pool72_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0013 : BasePool := (.node gPool6p72_pool72_part_0009
    gPool6p72_pool72_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0014 : BasePool := (.node gPool6p72_pool72_part_0006
    gPool6p72_pool72_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0015 : BasePool := (.leaf ⟨((385, 364, 8248), (-7060,
    4295,
    140), (-4280, -7052, 511)), 1, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0016 : BasePool := (.leaf ⟨((-1375,
    7732, -2576), (-3500, 1799, 7268), (7360, 2300, 2975)), 4, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0017 : BasePool := (.node gPool6p72_pool72_part_0015
    gPool6p72_pool72_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0018 : BasePool := (.leaf ⟨((-1375, 3500, 7360), (6700,
    4735, -1000), (-4640, 5800, -3625)), 2, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0019 : BasePool := (.leaf ⟨((-2205, 3210, 7290), (7578,
    -1485, 2946), (2454, 7470, -2547)), 0, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0020 : BasePool := (.node gPool6p72_pool72_part_0018
    gPool6p72_pool72_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0021 : BasePool := (.node gPool6p72_pool72_part_0017
    gPool6p72_pool72_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0022 : BasePool := (.leaf ⟨((8163, 270, 1266), (-834,
    -5085,
    6462), (990, -6510, -4995)), 0, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0023 : BasePool := (.leaf ⟨((2349, -3618, -7050), (-1218,
    7101, -4050), (7830, 2190, 1485)), 0, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0024 : BasePool := (.node gPool6p72_pool72_part_0022
    gPool6p72_pool72_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0025 : BasePool := (.leaf ⟨((5575, 140, 6100), (-5860,
    2425,
    5300), (-1700, -7900, 1735)), 3, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0026 : BasePool := (.leaf ⟨((-2205, -3210, -7290),
    (-7578,
    -1485, 2946), (-2454, 7470, -2547)), 0, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0027 : BasePool := (.node gPool6p72_pool72_part_0025
    gPool6p72_pool72_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0028 : BasePool := (.node gPool6p72_pool72_part_0024
    gPool6p72_pool72_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0029 : BasePool := (.node gPool6p72_pool72_part_0021
    gPool6p72_pool72_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0030 : BasePool := (.node gPool6p72_pool72_part_0014
    gPool6p72_pool72_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0031 : BasePool := (.leaf ⟨((-189, -4230, -7098), (-7530,
    -2835, 1890), (-3402, 6510,
    -3789)), 0, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0032 : BasePool := (.leaf ⟨((4031, 4808, -5380), (-5800,
    5825, 860), (4292, 3356, 6215)),
    1, 1, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0033 : BasePool := (.node gPool6p72_pool72_part_0031
    gPool6p72_pool72_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0034 : BasePool := (.leaf ⟨((5921, -4672, 3380), (-3760,
    545, 7340), (-4372, -6796,
    -1735)), 1, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0035 : BasePool := (.leaf ⟨((6625, 640, 4900), (1424,
    -8095,
    -868), (4732, 1540, -6599)),
    1, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0036 : BasePool := (.node gPool6p72_pool72_part_0034
    gPool6p72_pool72_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0037 : BasePool := (.node gPool6p72_pool72_part_0033
    gPool6p72_pool72_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0038 : BasePool := (.leaf ⟨((-575, -2360, 7900), (7064,
    -4225, -748), (4252, 6700,
    2311)), 1, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0039 : BasePool := (.leaf ⟨((-3487, -2020, -7216), (5380,
    -6215, -860), (-5216, -5060,
    3937)), 1, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0040 : BasePool := (.node gPool6p72_pool72_part_0038
    gPool6p72_pool72_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0041 : BasePool := (.leaf ⟨((-1193, -2960, 7624), (-7120,
    -3415, -2440), (4024,
    -6920, -2057)), 1, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0042 : BasePool := (.leaf ⟨((-343, 1160, -8176), (-8200,
    -1015, 200), (-976, 8120,
    1193)), 1, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0043 : BasePool := (.node gPool6p72_pool72_part_0041
    gPool6p72_pool72_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0044 : BasePool := (.node gPool6p72_pool72_part_0040
    gPool6p72_pool72_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0045 : BasePool := (.node gPool6p72_pool72_part_0037
    gPool6p72_pool72_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0046 : BasePool := (.leaf ⟨((-6905, -860, -4460), (3676,
    -5825,
    -4568), (-2668, -5800, 5249)), 1, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0047 : BasePool := (.leaf ⟨((377, -580, -8236), (7780,
    2785,
    160),
    (2764, -7760, 673)), 1, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0048 : BasePool := (.node gPool6p72_pool72_part_0046
    gPool6p72_pool72_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0049 : BasePool := (.leaf ⟨((185, 4004, -7228), (-8060,
    -1505,
    -1040), (-1820, 7072, 3871)), 1, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0050 : BasePool := (.leaf ⟨((3335, 4988, 5684), (-7420,
    959,
    3512),
    (1460, -6520, 4865)), 1, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0051 : BasePool := (.node gPool6p72_pool72_part_0049
    gPool6p72_pool72_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0052 : BasePool := (.node gPool6p72_pool72_part_0048
    gPool6p72_pool72_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0053 : BasePool := (.leaf ⟨((-8135, -20, -1460), (-340,
    8063,
    1784), (1420, 1816, -7937)), 1, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0054 : BasePool := (.leaf ⟨((7415, -1288, 3416), (-3080,
    -6359, 4288),
    (1960, -5120, -6185)), 1, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0055 : BasePool := (.node gPool6p72_pool72_part_0053
    gPool6p72_pool72_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0056 : BasePool := (.leaf ⟨((6535, -4124, 2932), (-5060,
    -5345,
    3760), (20, -4768, -6751)), 1, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0057 : BasePool := (.leaf ⟨((1535, -7756, 2408), (-140,
    2425, 7900),
    (-8120, -1508, 319)), 1, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0058 : BasePool := (.node gPool6p72_pool72_part_0056
    gPool6p72_pool72_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0059 : BasePool := (.node gPool6p72_pool72_part_0055
    gPool6p72_pool72_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0060 : BasePool := (.node gPool6p72_pool72_part_0052
    gPool6p72_pool72_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0061 : BasePool := (.node gPool6p72_pool72_part_0045
    gPool6p72_pool72_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0062 : BasePool := (.node gPool6p72_pool72_part_0030
    gPool6p72_pool72_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0063 : BasePool := (.leaf ⟨((2015,
    -5200, -6100), (2720, -5473, 5564), (-7540, -3364, 377)), 1, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0064 : BasePool := (.leaf ⟨((1865, -1264,
    7952), (-3440, 7255, 1960), (-7280, -3752, 1111)), 1, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0065 : BasePool := (.node gPool6p72_pool72_part_0063
    gPool6p72_pool72_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0066 : BasePool := (.leaf ⟨((-1375,
    -7732, 2576), (3500, 1799, 7268), (-7360, 2300, 2975)), 1, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0067 : BasePool := (.leaf ⟨((2233, -2156,
    -7660), (4756, -6017, 3080), (-6380, -5240, -385)), 2, 1, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0068 : BasePool := (.node gPool6p72_pool72_part_0066
    gPool6p72_pool72_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0069 : BasePool := (.node gPool6p72_pool72_part_0065
    gPool6p72_pool72_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0070 : BasePool := (.leaf ⟨((1609, 1312, 8000), (6880,
    -4535, -640), (4288, 6784, -1975)), 2, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0071 : BasePool := (.leaf ⟨((-2015,
    -2720, -7540), (-7312, 3809, 580), (3284, 6812, -3335)), 2, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0072 : BasePool := (.node gPool6p72_pool72_part_0070
    gPool6p72_pool72_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0073 : BasePool := (.leaf ⟨((1495,
    4960, 6440), (1568, -6601, 4720), (7976, 368, -2135)), 2, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0074 : BasePool := (.leaf ⟨((5855, 1040,
    5740), (1312, -8159, 140), (5684, 812, -5945)), 2, 1, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0075 : BasePool := (.node gPool6p72_pool72_part_0073
    gPool6p72_pool72_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0076 : BasePool := (.node gPool6p72_pool72_part_0072
    gPool6p72_pool72_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0077 : BasePool := (.node gPool6p72_pool72_part_0069
    gPool6p72_pool72_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0078 : BasePool := (.leaf ⟨((4105, 3160, 6440), (-5464,
    6185, 448), (-4648, -4480, 5161)), 2, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0079 : BasePool := (.leaf ⟨((-1697, -3020, -7504), (4820,
    -6535, 1540), (-6496, -4060, 3103)), 2, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0080 : BasePool := (.node gPool6p72_pool72_part_0078
    gPool6p72_pool72_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0081 : BasePool := (.leaf ⟨((3415, 3760, -6520), (-6224,
    -2615, -4768), (-4232, 6880, 1751)), 2, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0082 : BasePool := (.leaf ⟨((-809, 7840, -2488), (-1312,
    2345, 7816), (8120, 1160, 1015)), 2, 3, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0083 : BasePool := (.node gPool6p72_pool72_part_0081
    gPool6p72_pool72_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0084 : BasePool := (.node gPool6p72_pool72_part_0080
    gPool6p72_pool72_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0085 : BasePool := (.leaf ⟨((4865, 3896, 5428), (-1160,
    7105, -4060), (-6580, 1628, 4729)), 2, 5,
    1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0086 : BasePool := (.leaf ⟨((-3415, -904, -7472), (2440,
    -7895, -160), (-7120, -2272, 3529)), 2, 5, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0087 : BasePool := (.node gPool6p72_pool72_part_0085
    gPool6p72_pool72_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0088 : BasePool := (.leaf ⟨((-6265, 4100, -3500), (1180,
    -4193, -7024), (-5260, -5824, 2593)), 2, 5,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0089 : BasePool := (.leaf ⟨((-7255, -1264, -3752),
    (-3440,
    -1865, 7280), (-1960, 7952, 1111)), 2, 5, 10,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0090 : BasePool := (.node gPool6p72_pool72_part_0088
    gPool6p72_pool72_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0091 : BasePool := (.node gPool6p72_pool72_part_0087
    gPool6p72_pool72_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0092 : BasePool := (.node gPool6p72_pool72_part_0084
    gPool6p72_pool72_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0093 : BasePool := (.node gPool6p72_pool72_part_0077
    gPool6p72_pool72_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0094 : BasePool := (.leaf ⟨((-3455, -428, 7496), (-4460,
    -6521, -2428),
    (6040, -5060, 2495)), 2, 5, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0095 : BasePool := (.leaf ⟨((3335, 1460, 7420), (-6380,
    4897, 1904), (-4060,
    -6496, 3103)), 2, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0096 : BasePool := (.node gPool6p72_pool72_part_0094
    gPool6p72_pool72_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0097 : BasePool := (.leaf ⟨((-1735, -7108, 3844), (580,
    -4031, -7192),
    (8060, -1240, 1345)), 2, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0098 : BasePool := (.leaf ⟨((-3905, 7192, -1156), (-7160,
    -4031, -892),
    (-1340, 580, 8135)), 2, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0099 : BasePool := (.node gPool6p72_pool72_part_0097
    gPool6p72_pool72_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0100 : BasePool := (.node gPool6p72_pool72_part_0096
    gPool6p72_pool72_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0101 : BasePool := (.leaf ⟨((4705, 388, -6784), (-5860,
    4409,
    -3812), (3440, 6980, 2785)), 2, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0102 : BasePool := (.leaf ⟨((-959, 4988, 6520), (-7420,
    -3335, 1460),
    (3512, -5684, 4865)), 3, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0103 : BasePool := (.node gPool6p72_pool72_part_0101
    gPool6p72_pool72_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0104 : BasePool := (.leaf ⟨((3017, 6256, -4480), (-5744,
    5033, 3160),
    (5120, 1960, 6185)), 3, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0105 : BasePool := (.leaf ⟨((2465, -6380, 4640), (3188,
    -3641, -6700), (7216,
    3788, 1375)), 3, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0106 : BasePool := (.node gPool6p72_pool72_part_0104
    gPool6p72_pool72_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0107 : BasePool := (.node gPool6p72_pool72_part_0103
    gPool6p72_pool72_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0108 : BasePool := (.node gPool6p72_pool72_part_0100
    gPool6p72_pool72_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0109 : BasePool := (.leaf ⟨((2465, -6380, 4640), (-7052,
    -3961, -1700), (3536, -3452, -6625)), 3, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0110 : BasePool := (.leaf ⟨((-1505, -2140, 7840), (-8068,
    1351, -1180), (-976, -7868, -2335)), 3, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0111 : BasePool := (.node gPool6p72_pool72_part_0109
    gPool6p72_pool72_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0112 : BasePool := (.leaf ⟨((185, -6020, 5660),
    (7868, -1601, -1960), (2524, 5432, 5695)), 3, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0113 : BasePool := (.leaf ⟨((-2233, 7756, -1780),
    (4756, 2783, 6160), (6380, 640, -5215)), 3, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0114 : BasePool := (.node gPool6p72_pool72_part_0112
    gPool6p72_pool72_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0115 : BasePool := (.node gPool6p72_pool72_part_0111
    gPool6p72_pool72_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0116 : BasePool := (.leaf ⟨((-1697, 3020,
    7504), (-4820, -6535, 1540), (6496, -4060, 3103)), 3, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0117 : BasePool := (.leaf ⟨((4409, -6980,
    -388), (-3812, -2785, 6784), (-5860, -3440, -4705)), 3, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0118 : BasePool := (.node gPool6p72_pool72_part_0116
    gPool6p72_pool72_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0119 : BasePool := (.leaf ⟨((-1799,
    -1780, -7868), (6668, -4865, -424), (-4540, -6440, 2495)), 3, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0120 : BasePool := (.leaf ⟨((3529, -160,
    -7472), (2272, 7895, 904), (7120, -2440, 3415)), 3, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0121 : BasePool := (.node gPool6p72_pool72_part_0119
    gPool6p72_pool72_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0122 : BasePool := (.node gPool6p72_pool72_part_0118
    gPool6p72_pool72_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0123 : BasePool := (.node gPool6p72_pool72_part_0115
    gPool6p72_pool72_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0124 : BasePool := (.node gPool6p72_pool72_part_0108
    gPool6p72_pool72_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0125 : BasePool := (.node gPool6p72_pool72_part_0093
    gPool6p72_pool72_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0126 : BasePool := (.node gPool6p72_pool72_part_0062
    gPool6p72_pool72_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0127 : BasePool := (.leaf ⟨((673, -160, 8236), (7760,
    2785,
    -580), (-2764, 7780, 377)), 3,
    3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0128 : BasePool := (.leaf ⟨((-1705, -5240, -6160),
    (-7304,
    -1705, 3472), (-3472, 6160, -4279)), 3, 3,
    11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0129 : BasePool := (.node gPool6p72_pool72_part_0127
    gPool6p72_pool72_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0130 : BasePool := (.leaf ⟨((6719, 220, 4808), (4708,
    1415,
    -6644), (-1000, 8140, 1025)), 3, 3,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0131 : BasePool := (.leaf ⟨((-3655, 7060, -2260), (116,
    -2465, -7888), (-7412, -3520, 991)), 3, 3, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0132 : BasePool := (.node gPool6p72_pool72_part_0130
    gPool6p72_pool72_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0133 : BasePool := (.node gPool6p72_pool72_part_0129
    gPool6p72_pool72_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0134 : BasePool := (.leaf ⟨((4553, 160, 6896), (4640,
    -6185,
    -2920), (5104, 5480, -3497)),
    3, 3, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0135 : BasePool := (.leaf ⟨((-6185, -160, -5480), (4640,
    -4553, -5104), (-2920, -6896, 3497)), 3,
    5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0136 : BasePool := (.node gPool6p72_pool72_part_0134
    gPool6p72_pool72_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0137 : BasePool := (.leaf ⟨((-65, -8008, 2044), (8120,
    319,
    1508), (-1540, 2020, 7865)), 3,
    6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0138 : BasePool := (.leaf ⟨((2135, 88, -7984), (5080,
    -6391,
    1288), (-6160, -5240, -1705)), 3, 6, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0139 : BasePool := (.node gPool6p72_pool72_part_0137
    gPool6p72_pool72_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0140 : BasePool := (.node gPool6p72_pool72_part_0136
    gPool6p72_pool72_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0141 : BasePool := (.node gPool6p72_pool72_part_0133
    gPool6p72_pool72_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0142 : BasePool := (.leaf ⟨((4535, -4640, 5120), (4640,
    6583, 1856), (-5120, 1856,
    6217)), 3, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0143 : BasePool := (.leaf ⟨((7265, -3716, -1312), (3940,
    6905, 2260), (80, -2612, 7841)),
    3, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0144 : BasePool := (.node gPool6p72_pool72_part_0142
    gPool6p72_pool72_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0145 : BasePool := (.leaf ⟨((-5215, -5120, -3860),
    (-5488,
    991, 6100), (-3316, 6412,
    -4025)), 4, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0146 : BasePool := (.leaf ⟨((-7255, 1960, -3440), (3752,
    1111, -7280), (-1264, -7952,
    -1865)), 4, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0147 : BasePool := (.node gPool6p72_pool72_part_0145
    gPool6p72_pool72_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0148 : BasePool := (.node gPool6p72_pool72_part_0144
    gPool6p72_pool72_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0149 : BasePool := (.leaf ⟨((3625, -5800, 4640), (-3928,
    -5879, -4280),
    (6304, -328, -5335)), 4, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0150 : BasePool := (.leaf ⟨((6625, -4900, -640), (2692,
    2681, 7340), (-4144,
    -6092, 3745)), 4, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0151 : BasePool := (.node gPool6p72_pool72_part_0149
    gPool6p72_pool72_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0152 : BasePool := (.leaf ⟨((-1271, -3928, 7160), (-1240,
    7255, 3760),
    (-8072, -496, -1705)), 4, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0153 : BasePool := (.leaf ⟨((-2815, 5260, -5720), (3916,
    6215, 3788),
    (6712, -1420, -4609)), 4, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0154 : BasePool := (.node gPool6p72_pool72_part_0152
    gPool6p72_pool72_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0155 : BasePool := (.node gPool6p72_pool72_part_0151
    gPool6p72_pool72_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0156 : BasePool := (.node gPool6p72_pool72_part_0148
    gPool6p72_pool72_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0157 : BasePool := (.node gPool6p72_pool72_part_0141
    gPool6p72_pool72_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0158 : BasePool := (.leaf ⟨((-2465, 7760,
    -1420), (-7424, -2785, -2332), (-2668, 580, 7801)), 4, 2, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0159 : BasePool := (.leaf ⟨((377, 580, 8236),
    (-7780, 2785, 160), (-2764, -7760, 673)), 4, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0160 : BasePool := (.node gPool6p72_pool72_part_0158
    gPool6p72_pool72_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0161 : BasePool := (.leaf ⟨((97, 2720, -7804),
    (-7120, -3935, -1460), (-4196, 6740, 2297)), 4, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0162 : BasePool := (.leaf ⟨((6457, -3100, 4124),
    (-3620, 1985, 7160), (-3676, -7400, 193)), 4, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0163 : BasePool := (.node gPool6p72_pool72_part_0161
    gPool6p72_pool72_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0164 : BasePool := (.node gPool6p72_pool72_part_0160
    gPool6p72_pool72_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0165 : BasePool := (.leaf ⟨((833, 4540,
    6856), (-7420, 3385, -1340), (-3544, -6020, 4417)), 4, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0166 : BasePool := (.leaf ⟨((673, 4400, -6964),
    (-8000, 2015, 500), (1964, 6700, 4423)), 4, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0167 : BasePool := (.node gPool6p72_pool72_part_0165
    gPool6p72_pool72_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0168 : BasePool := (.leaf ⟨((4553, 2320, 6496),
    (6160, 2135, -5080), (-3104, 7640, -553)), 4, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0169 : BasePool := (.leaf ⟨((3497, -5480, 5104), (2920,
    6185, 4640), (-6896, -160, 4553)), 4, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0170 : BasePool := (.node gPool6p72_pool72_part_0168
    gPool6p72_pool72_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0171 : BasePool := (.node gPool6p72_pool72_part_0167
    gPool6p72_pool72_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0172 : BasePool := (.node gPool6p72_pool72_part_0164
    gPool6p72_pool72_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0173 : BasePool := (.leaf ⟨((-7745,
    2876, -232), (1660, 4985, 6380), (2360, 5932, -5249)), 4, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0174 : BasePool := (.leaf ⟨((2135, 6160,
    5080), (2320, 4553, -6496), (-7640, 3104, -553)), 4, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0175 : BasePool := (.node gPool6p72_pool72_part_0173
    gPool6p72_pool72_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0176 : BasePool := (.leaf ⟨((-3335,
    -5860, -4780), (-580, 5407, -6224), (7540, -2176, -2593)), 4, 5, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0177 : BasePool := (.leaf ⟨((-2345,
    -1312, -7816), (7840, 809, -2488), (1160, -8120, 1015)), 4, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0178 : BasePool := (.node gPool6p72_pool72_part_0176
    gPool6p72_pool72_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0179 : BasePool := (.node gPool6p72_pool72_part_0175
    gPool6p72_pool72_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0180 : BasePool := (.leaf ⟨((7105, 1508, 3944), (-3740,
    5831, 4508), (-1960, -5660, 5695)), 4, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0181 : BasePool := (.leaf ⟨((6905, 3052, 3364), (-4340,
    6239, 3248), (-1340, -4480, 6815)), 4, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0182 : BasePool := (.node gPool6p72_pool72_part_0180
    gPool6p72_pool72_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0183 : BasePool := (.leaf ⟨((-7315, 3230, 2090), (3230,
    2717, 7106), (2090, 7106, -3667)), 1, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0184 : BasePool := (.leaf ⟨((-1245,
    -5310, 6210), (7326, -3507, -1530), (3618, 5274, 5235)), 0, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0185 : BasePool := (.node gPool6p72_pool72_part_0183
    gPool6p72_pool72_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0186 : BasePool := (.node gPool6p72_pool72_part_0182
    gPool6p72_pool72_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0187 : BasePool := (.node gPool6p72_pool72_part_0179
    gPool6p72_pool72_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0188 : BasePool := (.node gPool6p72_pool72_part_0172
    gPool6p72_pool72_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0189 : BasePool := (.node gPool6p72_pool72_part_0157
    gPool6p72_pool72_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0190 : BasePool := (.leaf ⟨((-5831, -1508, -5660), (3740,
    -7105, -1960), (-4508, -3944,
    5695)), 1, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0191 : BasePool := (.leaf ⟨((2887, -5684, 5260), (4084,
    5887, 4120), (-6580, 1160, 4865)),
    1, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0192 : BasePool := (.node gPool6p72_pool72_part_0190
    gPool6p72_pool72_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0193 : BasePool := (.leaf ⟨((-8159, -1040, -812), (1312,
    -5855, -5684), (140, -5740, 5945)),
    1, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0194 : BasePool := (.leaf ⟨((-5447, 6100, -1196), (-500,
    -2015, -8000), (-6196, -5200, 1697)), 1,
    2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0195 : BasePool := (.node gPool6p72_pool72_part_0193
    gPool6p72_pool72_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0196 : BasePool := (.node gPool6p72_pool72_part_0192
    gPool6p72_pool72_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0197 : BasePool := (.leaf ⟨((-1823, 3280, -7364), (640,
    7585, 3220), (8036, 140,
    -1927)), 1, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0198 : BasePool := (.leaf ⟨((-319, -7192, 4060), (-6920,
    -1985, -4060), (4508, -3556,
    -5945)), 2, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0199 : BasePool := (.node gPool6p72_pool72_part_0197
    gPool6p72_pool72_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0200 : BasePool := (.leaf ⟨((4295, -3940, 5860), (-5732,
    -5951, 200), (4124,
    -4168, -5825)), 2, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0201 : BasePool := (.leaf ⟨((-8095, 640, -1540), (1232,
    -2849, -7660), (-1124,
    -7732, 2695)), 3, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0202 : BasePool := (.node gPool6p72_pool72_part_0200
    gPool6p72_pool72_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0203 : BasePool := (.node gPool6p72_pool72_part_0199
    gPool6p72_pool72_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0204 : BasePool := (.node gPool6p72_pool72_part_0196
    gPool6p72_pool72_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0205 : BasePool := (.leaf ⟨((-265, -5720, 5960), (-7592,
    2519, 2080), (-3256, -5408, -5335)), 3, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0206 : BasePool := (.leaf ⟨((-1735, -3380, -7340),
    (-4372,
    -5921, 3760), (-6796, 4672, -545)), 4, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0207 : BasePool := (.node gPool6p72_pool72_part_0205
    gPool6p72_pool72_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0208 : BasePool := (.leaf ⟨((-2825, 7400, 2360),
    (-5272, -3671, 5200), (5704, 272, 5975)), 4, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0209 : BasePool := (.leaf ⟨((-2547, -2946, -7290),
    (7470, 1485, -3210), (2454, -7578, 2205)), 0, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0210 : BasePool := (.node gPool6p72_pool72_part_0208
    gPool6p72_pool72_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0211 : BasePool := (.node gPool6p72_pool72_part_0207
    gPool6p72_pool72_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0212 : BasePool := (.leaf ⟨((-6185, 448,
    5464), (4480, 5161, 4648), (-3160, 6440, -4105)), 1, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0213 : BasePool := (.leaf ⟨((-5153, -6304,
    1420), (4304, -4703, -5260), (4820, -2540, 6215)), 3, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0214 : BasePool := (.node gPool6p72_pool72_part_0212
    gPool6p72_pool72_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0215 : BasePool := (.leaf ⟨((5191, -812,
    -6380), (-4060, 5945, -4060), (4988, 5684, 3335)), 1, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0216 : BasePool := (.leaf ⟨((-4673, -6440, 2236),
    (-3640, 65, -7420), (5764, -5180, -2873)), 1, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0217 : BasePool := (.node gPool6p72_pool72_part_0215
    gPool6p72_pool72_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0218 : BasePool := (.node gPool6p72_pool72_part_0214
    gPool6p72_pool72_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0219 : BasePool := (.node gPool6p72_pool72_part_0211
    gPool6p72_pool72_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0220 : BasePool := (.node gPool6p72_pool72_part_0204
    gPool6p72_pool72_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0221 : BasePool := (.leaf ⟨((-3455, -5740, 4840), (7508,
    -2681, 2180), (56, 5308, 6335)), 3, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0222 : BasePool := (.leaf ⟨((-6185,
    -1960, 5120), (-5480, 1985, -5860), (160, -7780, -2785)), 4, 0, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0223 : BasePool := (.node gPool6p72_pool72_part_0221
    gPool6p72_pool72_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0224 : BasePool := (.leaf ⟨((-2551, 7832, 680), (6040,
    1495,
    5440), (5032, 2176, -6185)), 1, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0225 : BasePool := (.leaf ⟨((1975,
    7360, -3200), (-1856, 3625, 7192), (7808, -1000, 2519)), 1, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0226 : BasePool := (.node gPool6p72_pool72_part_0224
    gPool6p72_pool72_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0227 : BasePool := (.node gPool6p72_pool72_part_0223
    gPool6p72_pool72_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0228 : BasePool := (.leaf ⟨((5975, -5200, -2360), (-272,
    -3671, 7400), (-5704, -5272, -2825)), 2, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0229 : BasePool := (.leaf ⟨((-6919, 1420, -4292), (2708,
    7585, -1856), (3620, -2960, -6815)), 4, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0230 : BasePool := (.node gPool6p72_pool72_part_0228
    gPool6p72_pool72_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0231 : BasePool := (.leaf ⟨((265, 1336, -8152), (-7160,
    4105, 440), (4120, 7048, 1289)), 2, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0232 : BasePool := (.leaf ⟨((7097, 580, -4196), (2780,
    -6815, 3760), (-3196, -4640, -6047)), 4, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0233 : BasePool := (.node gPool6p72_pool72_part_0231
    gPool6p72_pool72_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0234 : BasePool := (.node gPool6p72_pool72_part_0230
    gPool6p72_pool72_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0235 : BasePool := (.node gPool6p72_pool72_part_0227
    gPool6p72_pool72_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0236 : BasePool := (.leaf ⟨((5953, 5704, 580), (-2696,
    2047,
    7540), (5060, -5620, 3335)), 1, 1, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0237 : BasePool := (.leaf ⟨((-6185, -680, 5440), (-5032,
    -2551, -6040), (2176, -7832, 1495)), 1, 1, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0238 : BasePool := (.node gPool6p72_pool72_part_0236
    gPool6p72_pool72_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0239 : BasePool := (.leaf ⟨((3415, -3760, 6520), (6224,
    -2615, -4768), (4232, 6880, 1751)), 3, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0240 : BasePool := (.leaf ⟨((1375, 6860, 4400), (8140,
    -1375, -400), (400, 4400, -6985)), 4, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0241 : BasePool := (.node gPool6p72_pool72_part_0239
    gPool6p72_pool72_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0242 : BasePool := (.node gPool6p72_pool72_part_0238
    gPool6p72_pool72_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0243 : BasePool := (.leaf ⟨((-3415, -6920, -2960),
    (-2440,
    -2057, 7624), (-7120, 4024, -1193)), 4, 5, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0244 : BasePool := (.leaf ⟨((4553, 3104, -6160), (6496,
    553,
    5080), (2320, -7640, -2135)), 1, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0245 : BasePool := (.node gPool6p72_pool72_part_0243
    gPool6p72_pool72_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0246 : BasePool := (.leaf ⟨((2687, -4780, -6184), (-20,
    6535, -5060), (7816, 1660, 2113)), 1, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0247 : BasePool := (.leaf ⟨((833, -4540, -6856), (7420,
    3385, -1340), (3544, -6020, 4417)), 1, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0248 : BasePool := (.node gPool6p72_pool72_part_0246
    gPool6p72_pool72_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0249 : BasePool := (.node gPool6p72_pool72_part_0245
    gPool6p72_pool72_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0250 : BasePool := (.node gPool6p72_pool72_part_0242
    gPool6p72_pool72_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0251 : BasePool := (.node gPool6p72_pool72_part_0235
    gPool6p72_pool72_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0252 : BasePool := (.node gPool6p72_pool72_part_0220
    gPool6p72_pool72_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0253 : BasePool := (.node gPool6p72_pool72_part_0189
    gPool6p72_pool72_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0254 : BasePool := (.node gPool6p72_pool72_part_0126
    gPool6p72_pool72_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0255 : BasePool := (.leaf ⟨((4703, 80, -6796), (-3200,
    -7265,
    -2300), (-5996, 3940, -4103)), 1, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0256 : BasePool := (.leaf ⟨((-8033, -1700, -944), (-580,
    -1735,
    8060), (-1856, 7900, 1567)), 1, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0257 : BasePool := (.node gPool6p72_pool72_part_0255
    gPool6p72_pool72_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0258 : BasePool := (.leaf ⟨((-3935, -6572, -3104), (6220,
    -4871, 2428), (-3760, -1180, 7265)), 1, 6, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0259 : BasePool := (.leaf ⟨((2135, -88, 7984), (-5080,
    -6391,
    1288), (6160, -5240, -1705)), 2, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0260 : BasePool := (.node gPool6p72_pool72_part_0258
    gPool6p72_pool72_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0261 : BasePool := (.node gPool6p72_pool72_part_0257
    gPool6p72_pool72_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0262 : BasePool := (.leaf ⟨((4025, -6412, 3316),
    (6100, 991, -5488), (3860, 5120, 5215)), 2, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0263 : BasePool := (.leaf ⟨((4183, 344, 7120), (-6056,
    -4183, 3760), (3760, -7120, -1865)), 3, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0264 : BasePool := (.node gPool6p72_pool72_part_0262
    gPool6p72_pool72_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0265 : BasePool := (.leaf ⟨((4553, 2320, -6496),
    (6160, 2135, 5080), (3104, -7640, -553)), 3, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0266 : BasePool := (.leaf ⟨((-809, -7840, 2488), (1312,
    2345, 7816), (-8120, 1160, 1015)), 3, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0267 : BasePool := (.node gPool6p72_pool72_part_0265
    gPool6p72_pool72_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0268 : BasePool := (.node gPool6p72_pool72_part_0264
    gPool6p72_pool72_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0269 : BasePool := (.node gPool6p72_pool72_part_0261
    gPool6p72_pool72_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0270 : BasePool := (.leaf ⟨((-65, 7364,
    -3752), (8260, 185, 220), (280, -3748, -7361)), 3, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0271 : BasePool := (.leaf ⟨((-7225, -116, -4012),
    (-3860, 2465, 6880), (1100, 7888, -2209)), 3, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0272 : BasePool := (.node gPool6p72_pool72_part_0270
    gPool6p72_pool72_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0273 : BasePool := (.leaf ⟨((2015, -4400,
    -6700), (-1760, 6497, -4796), (7820, 2596, 647)), 3, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0274 : BasePool := (.leaf ⟨((-1663, -7400,
    -3284), (440, 3265, -7580), (8084, -1700, -263)), 4, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0275 : BasePool := (.node gPool6p72_pool72_part_0273
    gPool6p72_pool72_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0276 : BasePool := (.node gPool6p72_pool72_part_0272
    gPool6p72_pool72_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0277 : BasePool := (.leaf ⟨((3385,
    -2092, 7244), (-3380, -7519, -592), (6740, -2720, -3935)), 4, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0278 : BasePool := (.leaf ⟨((-1535,
    -6412, -4984), (-6580, -1991, 4588), (-4760, 4820, -4735)), 4, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0279 : BasePool := (.node gPool6p72_pool72_part_0277
    gPool6p72_pool72_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0280 : BasePool := (.leaf ⟨((-5945, -812, -5684), (-4060,
    -5191, 4988), (-4060, 6380, 3335)), 1, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0281 : BasePool := (.leaf ⟨((5369, -6220, 892), (-6092,
    -4865, 2744), (-1540, -2440, -7745)), 2, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0282 : BasePool := (.node gPool6p72_pool72_part_0280
    gPool6p72_pool72_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0283 : BasePool := (.node gPool6p72_pool72_part_0279
    gPool6p72_pool72_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0284 : BasePool := (.node gPool6p72_pool72_part_0276
    gPool6p72_pool72_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0285 : BasePool := (.node gPool6p72_pool72_part_0269
    gPool6p72_pool72_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0286 : BasePool := (.leaf ⟨((6457, 3100, -4124), (3620,
    1985, 7160), (3676, -7400, 193)), 1,
    2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0287 : BasePool := (.leaf ⟨((1985, 7976, -868), (-1960,
    -385, -8020), (-7780, 2132, 1799)), 1, 6, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0288 : BasePool := (.node gPool6p72_pool72_part_0286
    gPool6p72_pool72_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0289 : BasePool := (.leaf ⟨((-7255, -2264, -3248),
    (-1960,
    7945, -1160), (3440, -248, -7511)), 4, 6,
    7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0290 : BasePool := (.leaf ⟨((-6185, 4640, -2920), (160,
    4553, 6896), (5480, 5104, -3497)), 4, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0291 : BasePool := (.node gPool6p72_pool72_part_0289
    gPool6p72_pool72_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0292 : BasePool := (.node gPool6p72_pool72_part_0288
    gPool6p72_pool72_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0293 : BasePool := (.leaf ⟨((1985, -7976, 868), (1960,
    -385,
    -8020), (7780, 2132, 1799)), 4, 6, 19,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0294 : BasePool := (.leaf ⟨((-4225, 6776, 2132), (3640,
    -65,
    7420), (6100, 4732, -2951)), 1, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0295 : BasePool := (.node gPool6p72_pool72_part_0293
    gPool6p72_pool72_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0296 : BasePool := (.leaf ⟨((-1375, -3500, -7360),
    (-6700,
    4735, -1000), (4640, 5800, -3625)), 3, 0, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0297 : BasePool := (.leaf ⟨((545, 7340, -3760), (340,
    3745,
    7360), (8240, -640, -55)), 1, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0298 : BasePool := (.node gPool6p72_pool72_part_0296
    gPool6p72_pool72_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0299 : BasePool := (.node gPool6p72_pool72_part_0295
    gPool6p72_pool72_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0300 : BasePool := (.node gPool6p72_pool72_part_0292
    gPool6p72_pool72_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0301 : BasePool := (.leaf ⟨((-7615, -2876, 1432), (1340,
    505, 8140), (-2920, 7732, 1)), 4,
    5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0302 : BasePool := (.leaf ⟨((3335, -7076, 2668), (-7540,
    -3335, 580), (580, -2668, -7801)), 4, 6, 10,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0303 : BasePool := (.node gPool6p72_pool72_part_0301
    gPool6p72_pool72_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0304 : BasePool := (.leaf ⟨((545, -7340, 3760), (-340,
    3745,
    7360), (-8240, -640, -55)), 4, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0305 : BasePool := (.leaf ⟨((2015, 8000, 500), (8000,
    -1975,
    -640), (-500, 640, -8225)), 1, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0306 : BasePool := (.node gPool6p72_pool72_part_0304
    gPool6p72_pool72_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0307 : BasePool := (.node gPool6p72_pool72_part_0303
    gPool6p72_pool72_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0308 : BasePool := (.leaf ⟨((-6185, 1960, -5120), (5480,
    1985, -5860), (-160, -7780, -2785)), 1, 0, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0309 : BasePool := (.leaf ⟨((-2785, 7760, 580), (7424,
    2465,
    2668), (2332, 1420, -7801)), 2, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0310 : BasePool := (.node gPool6p72_pool72_part_0308
    gPool6p72_pool72_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0311 : BasePool := (.leaf ⟨((-1495, -7832, -2176),
    (-6040,
    2551, -5032), (5440, 680, -6185)), 3, 5, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0312 : BasePool := (.leaf ⟨((-3335, 5060, 5620), (-580,
    5953, -5704), (-7540, -2696, -2047)), 3, 6, 13,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0313 : BasePool := (.node gPool6p72_pool72_part_0311
    gPool6p72_pool72_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0314 : BasePool := (.node gPool6p72_pool72_part_0310
    gPool6p72_pool72_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0315 : BasePool := (.node gPool6p72_pool72_part_0307
    gPool6p72_pool72_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0316 : BasePool := (.node gPool6p72_pool72_part_0300
    gPool6p72_pool72_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0317 : BasePool := (.node gPool6p72_pool72_part_0285
    gPool6p72_pool72_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0318 : BasePool := (.leaf ⟨((-65, 8120, 1540), (-280,
    1537,
    -8116),
    (-8260, -116, 263)), 3, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0319 : BasePool := (.leaf ⟨((4871, 6220, 2428), (-6572,
    3935, 3104), (1180,
    -3760, 7265)), 4, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0320 : BasePool := (.node gPool6p72_pool72_part_0318
    gPool6p72_pool72_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0321 : BasePool := (.leaf ⟨((4001, -20, -7232), (-1268,
    8135, -724), (7120,
    1460, 3935)), 4, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0322 : BasePool := (.leaf ⟨((-4365, 5970, 3690), (-6930,
    -2979, -3378), (-1110,
    -4878, 6579)), 0, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0323 : BasePool := (.node gPool6p72_pool72_part_0321
    gPool6p72_pool72_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0324 : BasePool := (.node gPool6p72_pool72_part_0320
    gPool6p72_pool72_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0325 : BasePool := (.leaf ⟨((6535, -4036, -3052), (1540,
    6335,
    -5080), (4820, 3448, 5761)), 4, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0326 : BasePool := (.leaf ⟨((-4365, -5970, -3690), (6930,
    -2979,
    -3378), (1110, -4878, 6579)), 0, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0327 : BasePool := (.node gPool6p72_pool72_part_0325
    gPool6p72_pool72_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0328 : BasePool := (.leaf ⟨((-6185, -4640, 2920), (-160,
    4553, 6896), (-5480, 5104, -3497)), 1, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0329 : BasePool := (.leaf ⟨((55, -7424, 3632), (640,
    3625,
    7400), (-8240, 232, 599)), 2, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0330 : BasePool := (.node gPool6p72_pool72_part_0328
    gPool6p72_pool72_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0331 : BasePool := (.node gPool6p72_pool72_part_0327
    gPool6p72_pool72_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0332 : BasePool := (.node gPool6p72_pool72_part_0324
    gPool6p72_pool72_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0333 : BasePool := (.leaf ⟨((4883, 494, -6650),
    (6194, 2717, 4750), (2470, -7790, 1235)), 2, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0334 : BasePool := (.leaf ⟨((-7585, -640, 3220), (2080,
    5335, 5960), (-2540, 6280, -4735)), 2, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0335 : BasePool := (.node gPool6p72_pool72_part_0333
    gPool6p72_pool72_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0336 : BasePool := (.leaf ⟨((3, 6210, -5454), (8046,
    1245, 1422), (1890, -5310, -6045)), 0, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0337 : BasePool := (.leaf ⟨((-4131, -1242, -7050), (7158,
    -819,
    -4050), (-90, -8130, 1485)), 0, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0338 : BasePool := (.node gPool6p72_pool72_part_0336
    gPool6p72_pool72_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0339 : BasePool := (.node gPool6p72_pool72_part_0335
    gPool6p72_pool72_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0340 : BasePool := (.leaf ⟨((4221, -1278, 6990),
    (4722, -5571, -3870), (5310, 5970, -2115)), 0, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0341 : BasePool := (.leaf ⟨((-2785, -3440, -6980),
    (-7120, -1865, 3760), (-3140, 7280, -2335)), 4, 0, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0342 : BasePool := (.node gPool6p72_pool72_part_0340
    gPool6p72_pool72_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0343 : BasePool := (.leaf ⟨((-435, 3870,
    7290), (6786, 4323, -1890), (-4698, 5886, -3405)), 0, 1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0344 : BasePool := (.leaf ⟨((435, -1674,
    -8082), (7830, 2643, -126), (2610, -7650, 1725)), 0, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0345 : BasePool := (.node gPool6p72_pool72_part_0343
    gPool6p72_pool72_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0346 : BasePool := (.node gPool6p72_pool72_part_0342
    gPool6p72_pool72_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0347 : BasePool := (.node gPool6p72_pool72_part_0339
    gPool6p72_pool72_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0348 : BasePool := (.node gPool6p72_pool72_part_0332
    gPool6p72_pool72_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0349 : BasePool := (.leaf ⟨((6045, -1890, -5310), (162,
    -7725, 2934), (-5634, -2250, -5613)), 0, 3, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0350 : BasePool := (.leaf ⟨((5897, -5704, -1000), (904,
    -503, 8200), (-5720, -5960, 265)), 1, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0351 : BasePool := (.node gPool6p72_pool72_part_0349
    gPool6p72_pool72_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0352 : BasePool := (.leaf ⟨((7873, -1736, -1820), (1736,
    -577, 8060), (-1820, -8060, -185)), 1, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0353 : BasePool := (.leaf ⟨((-727, -736, -8200), (-4064,
    -7127, 1000), (-7160, 4120, 265)), 1, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0354 : BasePool := (.node gPool6p72_pool72_part_0352
    gPool6p72_pool72_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0355 : BasePool := (.node gPool6p72_pool72_part_0351
    gPool6p72_pool72_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0356 : BasePool := (.leaf ⟨((959, -388, -8200), (-4100,
    -7175, -140), (-7112, 4084, -1025)), 1, 1,
    11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0357 : BasePool := (.leaf ⟨((4487, 4916, -4900), (116,
    -5887, -5800), (-6940, 3080, -3265)), 1, 1, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0358 : BasePool := (.node gPool6p72_pool72_part_0356
    gPool6p72_pool72_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0359 : BasePool := (.leaf ⟨((7687, 316, -3020), (2684,
    3137,
    7160), (1420, -7640, 2815)), 1, 1, 18,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0360 : BasePool := (.leaf ⟨((65, -3640, -7420), (6776,
    -4225, 2132), (-4732, -6100, 2951)), 1, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0361 : BasePool := (.node gPool6p72_pool72_part_0359
    gPool6p72_pool72_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0362 : BasePool := (.node gPool6p72_pool72_part_0358
    gPool6p72_pool72_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0363 : BasePool := (.node gPool6p72_pool72_part_0355
    gPool6p72_pool72_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0364 : BasePool := (.leaf ⟨((-1345, -1240, 8060), (-5704,
    -5695, -1828), (5828, -5860, 71)),
    1, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0365 : BasePool := (.leaf ⟨((6905, 140, -4540), (556,
    -8225,
    592), (-4508, -800, -6881)), 1, 3, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0366 : BasePool := (.node gPool6p72_pool72_part_0364
    gPool6p72_pool72_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0367 : BasePool := (.leaf ⟨((-4535, -4640, -5120), (3616,
    3625, -6488), (5888, -5800, 41)), 1, 3, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0368 : BasePool := (.leaf ⟨((-3233, -5456, -5300), (4544,
    3233, -6100), (6100, -5300, 1735)), 1, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0369 : BasePool := (.node gPool6p72_pool72_part_0367
    gPool6p72_pool72_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0370 : BasePool := (.node gPool6p72_pool72_part_0366
    gPool6p72_pool72_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0371 : BasePool := (.leaf ⟨((4553, -6304, -2800), (-6496,
    -5047, 800), (-2320, 1760, -7735)), 1, 4,
    3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0372 : BasePool := (.leaf ⟨((7295, -2260, -3160), (2668,
    7801, 580), (2824, -1532, 7615)), 1, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0373 : BasePool := (.node gPool6p72_pool72_part_0371
    gPool6p72_pool72_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0374 : BasePool := (.leaf ⟨((-6913, 1484, 4280), (-4084,
    1337, -7060), (-1960, -8020, -385)), 1, 4, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0375 : BasePool := (.leaf ⟨((-1015, 8120, 1160), (2488,
    -809, 7840), (7816, 1312, -2345)), 1, 4, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0376 : BasePool := (.node gPool6p72_pool72_part_0374
    gPool6p72_pool72_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0377 : BasePool := (.node gPool6p72_pool72_part_0373
    gPool6p72_pool72_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0378 : BasePool := (.node gPool6p72_pool72_part_0370
    gPool6p72_pool72_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0379 : BasePool := (.node gPool6p72_pool72_part_0363
    gPool6p72_pool72_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0380 : BasePool := (.node gPool6p72_pool72_part_0348
    gPool6p72_pool72_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0381 : BasePool := (.node gPool6p72_pool72_part_0317
    gPool6p72_pool72_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0382 : BasePool := (.leaf ⟨((545, -3616, 7412), (8240,
    545,
    -340), (-340, 7412, 3641)), 1, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0383 : BasePool := (.leaf ⟨((-4535, 6880, 640), (-6880,
    -4567, 344),
    (640, -344, 8233)), 1, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0384 : BasePool := (.node gPool6p72_pool72_part_0382
    gPool6p72_pool72_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0385 : BasePool := (.leaf ⟨((2335, 6880, 3940), (-3760,
    4577, -5764),
    (-6980, -164, 4423)), 1, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0386 : BasePool := (.leaf ⟨((-2615, 7504, 2272), (-7760,
    -2135, -1880),
    (-1120, -2728, 7721)), 1, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0387 : BasePool := (.node gPool6p72_pool72_part_0385
    gPool6p72_pool72_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0388 : BasePool := (.node gPool6p72_pool72_part_0384
    gPool6p72_pool72_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0389 : BasePool := (.leaf ⟨((-3415, -904, 7472), (2440,
    -7895, 160), (7120, 2272, 3529)), 1, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0390 : BasePool := (.leaf ⟨((-65, -3752, -7364), (280,
    -7361,
    3748), (-8260, -220, 185)), 1, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0391 : BasePool := (.node gPool6p72_pool72_part_0389
    gPool6p72_pool72_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0392 : BasePool := (.leaf ⟨((-5345, 6304, 28), (6160,
    5215,
    1780), (1340, 1172, -8071)), 1, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0393 : BasePool := (.leaf ⟨((-6665, 2008, 4456), (-680,
    7081, -4208),
    (-4840, -3760, -5545)), 1, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0394 : BasePool := (.node gPool6p72_pool72_part_0392
    gPool6p72_pool72_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0395 : BasePool := (.node gPool6p72_pool72_part_0391
    gPool6p72_pool72_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0396 : BasePool := (.node gPool6p72_pool72_part_0388
    gPool6p72_pool72_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0397 : BasePool := (.leaf ⟨((4345, 4060, -5740),
    (-6692, 319, -4840), (-2156, 7192, 3455)), 2, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0398 : BasePool := (.leaf ⟨((-4865, 6580, 1160), (5428,
    4729, -4060), (-3896, -1628, -7105)), 2, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0399 : BasePool := (.node gPool6p72_pool72_part_0397
    gPool6p72_pool72_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0400 : BasePool := (.leaf ⟨((4255, 5440, -4540),
    (-1072, 5729, 5860), (7004, -2428, 3655)), 2, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0401 : BasePool := (.leaf ⟨((-4087, -3016, 6520), (584,
    7337, 3760), (-7160, 2320, -3415)), 2, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0402 : BasePool := (.node gPool6p72_pool72_part_0400
    gPool6p72_pool72_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0403 : BasePool := (.node gPool6p72_pool72_part_0399
    gPool6p72_pool72_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0404 : BasePool := (.leaf ⟨((-1343, -2024,
    -7900), (7976, 1343, -1700), (1700, -7900, 1735)), 2, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0405 : BasePool := (.leaf ⟨((-3335, -6380,
    -4060), (308, 4319, -7040), (7556, -2992, -1505)), 2, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0406 : BasePool := (.node gPool6p72_pool72_part_0404
    gPool6p72_pool72_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0407 : BasePool := (.leaf ⟨((7609,
    -3188, 500), (-3220, -7585, 640), (212, -784, -8225)), 2, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0408 : BasePool := (.leaf ⟨((-4025, 6100,
    3860), (-1388, -4991, 6440), (7084, 2488, 3455)), 2, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0409 : BasePool := (.node gPool6p72_pool72_part_0407
    gPool6p72_pool72_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0410 : BasePool := (.node gPool6p72_pool72_part_0406
    gPool6p72_pool72_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0411 : BasePool := (.node gPool6p72_pool72_part_0403
    gPool6p72_pool72_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0412 : BasePool := (.node gPool6p72_pool72_part_0396
    gPool6p72_pool72_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0413 : BasePool := (.leaf ⟨((193, -4124, 7160), (3676,
    6457,
    3620), (-7400, 3100, 1985)), 2, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0414 : BasePool := (.leaf ⟨((3455, 3860, -6440), (4372,
    4729, 5180), (6104, -5572, -65)), 2, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0415 : BasePool := (.node gPool6p72_pool72_part_0413
    gPool6p72_pool72_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0416 : BasePool := (.leaf ⟨((-577, 1736, -8060), (-1736,
    7873, 1820), (8060, 1820, -185)), 2, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0417 : BasePool := (.leaf ⟨((4553, -5104, -4640), (-6896,
    -3497, -2920), (-160, 5480, -6185)), 2, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0418 : BasePool := (.node gPool6p72_pool72_part_0416
    gPool6p72_pool72_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0419 : BasePool := (.node gPool6p72_pool72_part_0415
    gPool6p72_pool72_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0420 : BasePool := (.leaf ⟨((-7879, -2428, 580), (-1700,
    6625, 4640), (-1828, 4304, -6815)), 2, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0421 : BasePool := (.leaf ⟨((-1607, -4124, 6980), (2876,
    -6943, -3440), (7580, 1760, 2785)), 2, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0422 : BasePool := (.node gPool6p72_pool72_part_0420
    gPool6p72_pool72_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0423 : BasePool := (.leaf ⟨((-1271, -8072, -1240),
    (-7160,
    1705, -3760), (3928, 496, -7255)), 2, 4, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0424 : BasePool := (.leaf ⟨((5695, -5660, -1960), (-4508,
    -5831, 3740), (-3944, -1508, -7105)), 2, 4, 19,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0425 : BasePool := (.node gPool6p72_pool72_part_0423
    gPool6p72_pool72_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0426 : BasePool := (.node gPool6p72_pool72_part_0422
    gPool6p72_pool72_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0427 : BasePool := (.node gPool6p72_pool72_part_0419
    gPool6p72_pool72_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0428 : BasePool := (.leaf ⟨((-4025, 6748, 2564), (-6500,
    -2111, -4648), (-3140,
    -4280, 6335)), 2, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0429 : BasePool := (.leaf ⟨((545, 7412, 3616), (-340,
    3641,
    -7412), (-8240, 340,
    545)), 2, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0430 : BasePool := (.node gPool6p72_pool72_part_0428
    gPool6p72_pool72_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0431 : BasePool := (.leaf ⟨((7465, 1408, -3256), (-3520,
    3881, -6392), (440, 7160,
    4105)), 2, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0432 : BasePool := (.leaf ⟨((-4985, 1660, 6380), (6500,
    -97,
    5104), (1100, 8096, -1247)),
    2, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0433 : BasePool := (.node gPool6p72_pool72_part_0431
    gPool6p72_pool72_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0434 : BasePool := (.node gPool6p72_pool72_part_0430
    gPool6p72_pool72_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0435 : BasePool := (.leaf ⟨((4865, 140, -6680), (-3020,
    7417, -2044), (5960, 3644,
    4417)), 2, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0436 : BasePool := (.leaf ⟨((-7775, -2324, 1568), (140,
    4295, 7060), (-2800, 6668,
    -4001)), 2, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0437 : BasePool := (.node gPool6p72_pool72_part_0435
    gPool6p72_pool72_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0438 : BasePool := (.leaf ⟨((2465, 116, 7888), (7060,
    3655,
    -2260), (-3520, 7412,
    991)), 2, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0439 : BasePool := (.leaf ⟨((-2785, -1348, -7664),
    (-7580,
    2311, 2348), (1760, 7820,
    -2015)), 2, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0440 : BasePool := (.node gPool6p72_pool72_part_0438
    gPool6p72_pool72_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0441 : BasePool := (.node gPool6p72_pool72_part_0437
    gPool6p72_pool72_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0442 : BasePool := (.node gPool6p72_pool72_part_0434
    gPool6p72_pool72_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0443 : BasePool := (.node gPool6p72_pool72_part_0427
    gPool6p72_pool72_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0444 : BasePool := (.node gPool6p72_pool72_part_0412
    gPool6p72_pool72_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0445 : BasePool := (.leaf ⟨((6815, -580, -4640),
    (-3620, 4537, -5884), (2960, 6884, 3487)), 2, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0446 : BasePool := (.leaf ⟨((-4535, -5888, -3616),
    (5120, 41, -6488), (4640, -5800, 3625)), 2, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0447 : BasePool := (.node gPool6p72_pool72_part_0445
    gPool6p72_pool72_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0448 : BasePool := (.leaf ⟨((185, 1820, -8060),
    (-1820, 7873, 1736), (8060, 1736, 577)), 2, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0449 : BasePool := (.leaf ⟨((7105, -4196, -472), (-4060,
    -6535, -3020), (1160, 2828, -7679)), 2, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0450 : BasePool := (.node gPool6p72_pool72_part_0448
    gPool6p72_pool72_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0451 : BasePool := (.node gPool6p72_pool72_part_0447
    gPool6p72_pool72_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0452 : BasePool := (.leaf ⟨((-6625, 4304,
    2428), (-4640, -6815, -580), (1700, -1828, 7879)), 2, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0453 : BasePool := (.leaf ⟨((2135, -4720,
    -6440), (-7760, 343, -2824), (1880, 6776, -4343)), 2, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0454 : BasePool := (.node gPool6p72_pool72_part_0452
    gPool6p72_pool72_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0455 : BasePool := (.leaf ⟨((2695,
    3740, -6860), (3364, -7105, -2552), (-7052, -1960, -3839)), 3, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0456 : BasePool := (.leaf ⟨((-4535,
    -640, 6880), (6784, -1975, 4288), (1312, 8000, 1609)), 3, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0457 : BasePool := (.node gPool6p72_pool72_part_0455
    gPool6p72_pool72_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0458 : BasePool := (.node gPool6p72_pool72_part_0454
    gPool6p72_pool72_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0459 : BasePool := (.node gPool6p72_pool72_part_0451
    gPool6p72_pool72_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0460 : BasePool := (.leaf ⟨((3457, -6100, -4376), (7340,
    1735, 3380), (-1576, -5300, 6143)), 3, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0461 : BasePool := (.leaf ⟨((5047, 1760, 6304), (800,
    7735,
    -2800), (-6496, 2320, 4553)), 3, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0462 : BasePool := (.node gPool6p72_pool72_part_0460
    gPool6p72_pool72_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0463 : BasePool := (.leaf ⟨((7687, 1700, -2516), (1700,
    3265, 7400), (2516, -7400, 2687)), 3, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0464 : BasePool := (.leaf ⟨((-97,
    1660, 8096), (6500, -4985, 1100), (5104, 6380, -1247)), 3, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0465 : BasePool := (.node gPool6p72_pool72_part_0463
    gPool6p72_pool72_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0466 : BasePool := (.node gPool6p72_pool72_part_0462
    gPool6p72_pool72_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0467 : BasePool := (.leaf ⟨((-2681, -4900, -6092),
    (-2692,
    6625, -4144), (7340, 640, -3745)), 3, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0468 : BasePool := (.leaf ⟨((673, -6100, 5536), (-3020,
    4985, 5860), (-7664, -2500, -1823)), 3, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0469 : BasePool := (.node gPool6p72_pool72_part_0467
    gPool6p72_pool72_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0470 : BasePool := (.leaf ⟨((1015, 6440, 5080), (-3944,
    -4105, 5992), (7192, -3160, 2569)), 3, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0471 : BasePool := (.leaf ⟨((-575, 7640, 3100), (7736,
    -575,
    2852), (2852, 3100, -7111)), 3, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0472 : BasePool := (.node gPool6p72_pool72_part_0470
    gPool6p72_pool72_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0473 : BasePool := (.node gPool6p72_pool72_part_0469
    gPool6p72_pool72_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0474 : BasePool := (.node gPool6p72_pool72_part_0466
    gPool6p72_pool72_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0475 : BasePool := (.node gPool6p72_pool72_part_0459
    gPool6p72_pool72_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0476 : BasePool := (.leaf ⟨((-4103, -3940, -5996), (2300,
    -7265, 3200), (-6796, -80, 4703)),
    3, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0477 : BasePool := (.leaf ⟨((4705, 3440, 5860), (-6784,
    2785, 3812), (-388, -6980, 4409)), 3, 3,
    18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0478 : BasePool := (.node gPool6p72_pool72_part_0476
    gPool6p72_pool72_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0479 : BasePool := (.leaf ⟨((-7097, 2780, 3196), (-580,
    -6815, 4640), (4196, 3760, 6047)), 3, 3,
    20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0480 : BasePool := (.leaf ⟨((-727, 736, -8200), (4064,
    -7127, -1000), (-7160, -4120, 265)), 3, 4, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0481 : BasePool := (.node gPool6p72_pool72_part_0479
    gPool6p72_pool72_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0482 : BasePool := (.node gPool6p72_pool72_part_0478
    gPool6p72_pool72_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0483 : BasePool := (.leaf ⟨((4865, 1780, 6440), (-6668,
    1799, 4540), (-424, -7868, 2495)),
    3, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0484 : BasePool := (.leaf ⟨((185, 220, -8260), (3748,
    7361,
    280), (7364, -3752, 65)), 3, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0485 : BasePool := (.node gPool6p72_pool72_part_0483
    gPool6p72_pool72_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0486 : BasePool := (.leaf ⟨((7615, 2180, -2360), (-2428,
    -71, -7900), (-2104, 7972, 575)), 3, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0487 : BasePool := (.leaf ⟨((3169, -1792, 7420), (6160,
    5345, -1340), (-4508, 6044, 3385)), 3, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0488 : BasePool := (.node gPool6p72_pool72_part_0486
    gPool6p72_pool72_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0489 : BasePool := (.node gPool6p72_pool72_part_0485
    gPool6p72_pool72_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0490 : BasePool := (.node gPool6p72_pool72_part_0482
    gPool6p72_pool72_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0491 : BasePool := (.leaf ⟨((7423, -2764, -2360), (-2164,
    -7673, 2180), (-2920, -1340,
    -7615)), 3, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0492 : BasePool := (.leaf ⟨((41, -5888, -5800), (-5120,
    4535, -4640), (6488, 3616,
    -3625)), 3, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0493 : BasePool := (.node gPool6p72_pool72_part_0491
    gPool6p72_pool72_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0494 : BasePool := (.leaf ⟨((3671, 5272, -5200), (7400,
    -2825, 2360), (-272,
    -5704, -5975)), 3, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0495 : BasePool := (.leaf ⟨((4735, -6280, -2540), (-6152,
    -2689, -4820), (2836,
    4652, -6215)), 3, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0496 : BasePool := (.node gPool6p72_pool72_part_0494
    gPool6p72_pool72_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0497 : BasePool := (.node gPool6p72_pool72_part_0493
    gPool6p72_pool72_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0498 : BasePool := (.leaf ⟨((-6625, -3452, 3536), (1700,
    3961,
    7052), (-4640, 6380, -2465)), 3, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0499 : BasePool := (.leaf ⟨((7255, -1576, -3632), (-1240,
    -8105,
    1040), (-3760, -368, -7351)), 3, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0500 : BasePool := (.node gPool6p72_pool72_part_0498
    gPool6p72_pool72_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0501 : BasePool := (.leaf ⟨((-7265, 3104, 2428), (3760,
    3935,
    6220), (1180, 6572, -4871)), 3, 6, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0502 : BasePool := (.leaf ⟨((1735, -6100, -5300), (7340,
    3457, -1576),
    (3380, -4376, 6143)), 3, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0503 : BasePool := (.node gPool6p72_pool72_part_0501
    gPool6p72_pool72_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0504 : BasePool := (.node gPool6p72_pool72_part_0500
    gPool6p72_pool72_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0505 : BasePool := (.node gPool6p72_pool72_part_0497
    gPool6p72_pool72_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0506 : BasePool := (.node gPool6p72_pool72_part_0490
    gPool6p72_pool72_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0507 : BasePool := (.node gPool6p72_pool72_part_0475
    gPool6p72_pool72_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0508 : BasePool := (.node gPool6p72_pool72_part_0444
    gPool6p72_pool72_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0509 : BasePool := (.node gPool6p72_pool72_part_0381
    gPool6p72_pool72_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p72_pool72_part_0510 : BasePool := (.node gPool6p72_pool72_part_0254
    gPool6p72_pool72_part_0509)

/-- Generated certificate root. -/
noncomputable def pool72 : BasePool := gPool6p72_pool72_part_0510

theorem pool72_ok : poolValid 19 29 dirs19 dirs29 pool72 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
