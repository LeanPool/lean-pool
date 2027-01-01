/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p52 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool52` for the quad geo pool6p52 case. -/
noncomputable abbrev gPool6p52_pool52_part_0000 : BasePool := (.leaf ⟨((4705, -3760, -5660), (-2624,
    5345, -5732), (6268, 5060, 1849)), 3, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0001 : BasePool := (.leaf ⟨((-1289, 440, 8152), (7048,
    -4105,
    1336), (4120, 7160, 265)), 3, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0002 : BasePool := (.node gPool6p52_pool52_part_0000
    gPool6p52_pool52_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0003 : BasePool := (.leaf ⟨((2465, -4640, 6380), (7216,
    -1375,
    -3788), (3188, 6700, 3641)), 3, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0004 : BasePool := (.leaf ⟨((-1183, 2320, 7844), (-4480,
    -6815,
    1340), (6844, -4060, 2233)), 3, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0005 : BasePool := (.node gPool6p52_pool52_part_0003
    gPool6p52_pool52_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0006 : BasePool := (.node gPool6p52_pool52_part_0002
    gPool6p52_pool52_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0007 : BasePool := (.leaf ⟨((-6359, -4288, -3080),
    (-5120, 6185, 1960), (1288, 3416, -7415)), 3, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0008 : BasePool := (.leaf ⟨((-4343, -5176, -4760), (3976,
    2807, -6680), (5800, -5800, 1015)), 3, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0009 : BasePool := (.node gPool6p52_pool52_part_0007
    gPool6p52_pool52_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0010 : BasePool := (.leaf ⟨((5545, 1040, 6040), (-6128,
    1079, 5440), (-104, -8128, 1495)), 3, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0011 : BasePool := (.leaf ⟨((-127, 8236, 680), (7636,
    377,
    -3140), (-3160, 580, -7615)), 3, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0012 : BasePool := (.node gPool6p52_pool52_part_0010
    gPool6p52_pool52_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0013 : BasePool := (.node gPool6p52_pool52_part_0009
    gPool6p52_pool52_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0014 : BasePool := (.node gPool6p52_pool52_part_0006
    gPool6p52_pool52_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0015 : BasePool := (.leaf ⟨((6815, 4480,
    1340), (3248, -6239, 4340), (3364, -3052, -6905)), 3, 4, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0016 : BasePool := (.leaf ⟨((2425, -4852,
    -6236), (-5300, 3839, -5048), (5860, 5480, -1985)), 3, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0017 : BasePool := (.node gPool6p52_pool52_part_0015
    gPool6p52_pool52_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0018 : BasePool := (.leaf ⟨((4255, 1628,
    -6896), (5060, -6329, 1628), (-4960, -5060, -4255)), 3, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0019 : BasePool := (.leaf ⟨((1705, -7888,
    -1784), (-3760, 841, -7312), (7160, 2320, -3415)), 3, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0020 : BasePool := (.node gPool6p52_pool52_part_0018
    gPool6p52_pool52_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0021 : BasePool := (.node gPool6p52_pool52_part_0017
    gPool6p52_pool52_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0022 : BasePool := (.leaf ⟨((4865, 424, 6668), (-6440,
    2495,
    4540), (-1780, -7868, 1799)), 3, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0023 : BasePool := (.leaf ⟨((2785,
    -7120, -3140), (3520, 4127, -6236), (6940, 764, 4423)), 3, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0024 : BasePool := (.node gPool6p52_pool52_part_0022
    gPool6p52_pool52_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0025 : BasePool := (.leaf ⟨((1985,
    -5480, -5860), (7400, 3583, -844), (3100, -5044, 5767)), 3, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0026 : BasePool := (.leaf ⟨((3745, -5488,
    -4916), (-7360, -3041, -2212), (-340, 5380, -6265)), 3, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0027 : BasePool := (.node gPool6p52_pool52_part_0025
    gPool6p52_pool52_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0028 : BasePool := (.node gPool6p52_pool52_part_0024
    gPool6p52_pool52_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0029 : BasePool := (.node gPool6p52_pool52_part_0021
    gPool6p52_pool52_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0030 : BasePool := (.node gPool6p52_pool52_part_0014
    gPool6p52_pool52_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0031 : BasePool := (.leaf ⟨((-6017, -5656, -340), (-4456,
    4417, 5380), (-3500, 4100, -6265)), 4, 1, 1,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0032 : BasePool := (.leaf ⟨((4031, 5608, 4540), (-5800,
    -575, 5860), (4292, -6044, 3655)), 4, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0033 : BasePool := (.node gPool6p52_pool52_part_0031
    gPool6p52_pool52_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0034 : BasePool := (.leaf ⟨((3935, -2720, -6740), (592,
    -7519, 3380), (-7244, -2092, -3385)), 4, 1, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0035 : BasePool := (.leaf ⟨((7255, -1960, 3440), (-2264,
    -7945, 248), (3248, -1160, -7511)), 4, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0036 : BasePool := (.node gPool6p52_pool52_part_0034
    gPool6p52_pool52_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0037 : BasePool := (.node gPool6p52_pool52_part_0033
    gPool6p52_pool52_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0038 : BasePool := (.leaf ⟨((-6815, -4060, -2320), (-196,
    4345, -7028), (4672, -5740, -3679)), 4,
    2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0039 : BasePool := (.leaf ⟨((6049, -2320, 5132), (-5632,
    -2465, 5524), (-20, -7540, -3385)), 4, 2, 11,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0040 : BasePool := (.node gPool6p52_pool52_part_0038
    gPool6p52_pool52_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0041 : BasePool := (.leaf ⟨((-4345, 1540, -6860), (-2884,
    -7745, 88), (-6412, 2440, 4609)), 4, 2, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0042 : BasePool := (.leaf ⟨((-3871, -1820, 7072), (-7228,
    -185, -4004), (1040, -8060, -1505)), 4, 2, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0043 : BasePool := (.node gPool6p52_pool52_part_0041
    gPool6p52_pool52_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0044 : BasePool := (.node gPool6p52_pool52_part_0040
    gPool6p52_pool52_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0045 : BasePool := (.node gPool6p52_pool52_part_0037
    gPool6p52_pool52_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0046 : BasePool := (.leaf ⟨((-2551, 6040, 5032), (7832,
    1495, 2176), (680, 5440,
    -6185)), 4, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0047 : BasePool := (.leaf ⟨((6337, -4060, 3416), (1820,
    -3335, -7340), (4984, 6380,
    -1663)), 4, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0048 : BasePool := (.node gPool6p52_pool52_part_0046
    gPool6p52_pool52_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0049 : BasePool := (.leaf ⟨((-457, 1120, 8176), (-7840,
    -2615, -80), (2576, -7760,
    1207)), 4, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0050 : BasePool := (.leaf ⟨((-5953, -5060, -2696), (-580,
    -3335, 7540), (-5704, 5620,
    2047)), 4, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0051 : BasePool := (.node gPool6p52_pool52_part_0049
    gPool6p52_pool52_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0052 : BasePool := (.node gPool6p52_pool52_part_0048
    gPool6p52_pool52_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0053 : BasePool := (.leaf ⟨((3671, 5200, 5272), (-272,
    5975,
    -5704),
    (-7400, 2360, 2825)), 4, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0054 : BasePool := (.leaf ⟨((-343, 4720, -6776), (-7760,
    2135, 1880), (2824,
    6440, 4343)), 4, 3, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0055 : BasePool := (.node gPool6p52_pool52_part_0053
    gPool6p52_pool52_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0056 : BasePool := (.leaf ⟨((727, 7160, 4064), (-8200,
    265,
    1000), (736,
    -4120, 7127)), 4, 3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0057 : BasePool := (.leaf ⟨((-1247, -5104, 6380), (704,
    -6497, -5060), (8140, -220,
    1415)), 4, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0058 : BasePool := (.node gPool6p52_pool52_part_0056
    gPool6p52_pool52_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0059 : BasePool := (.node gPool6p52_pool52_part_0055
    gPool6p52_pool52_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0060 : BasePool := (.node gPool6p52_pool52_part_0052
    gPool6p52_pool52_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0061 : BasePool := (.node gPool6p52_pool52_part_0045
    gPool6p52_pool52_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0062 : BasePool := (.node gPool6p52_pool52_part_0030
    gPool6p52_pool52_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0063 : BasePool := (.leaf ⟨((-991, 7888, 2260),
    (-3520, -2465, 7060), (7412, -116, 3655)), 4, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0064 : BasePool := (.leaf ⟨((641, 6712, 4780), (-680,
    -4735, 6740), (8212, -916, 185)), 4, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0065 : BasePool := (.node gPool6p52_pool52_part_0063
    gPool6p52_pool52_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0066 : BasePool := (.leaf ⟨((-55, 640, -8240), (1408,
    -8119, -640), (-8144, -1408, -55)), 4, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0067 : BasePool := (.leaf ⟨((-4543, 4924, 4840), (-4676,
    -6457, 2180), (5080, -1540, 6335)), 4, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0068 : BasePool := (.node gPool6p52_pool52_part_0066
    gPool6p52_pool52_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0069 : BasePool := (.node gPool6p52_pool52_part_0065
    gPool6p52_pool52_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0070 : BasePool := (.leaf ⟨((-575, -3100,
    7640), (6628, -4729, -1420), (4904, 6028, 2815)), 4, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0071 : BasePool := (.leaf ⟨((4831, 5792, 3380),
    (-2320, -2465, 7540), (6292, -5356, 185)), 4, 4, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0072 : BasePool := (.node gPool6p52_pool52_part_0070
    gPool6p52_pool52_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0073 : BasePool := (.leaf ⟨((385, 4280, -7060),
    (1960, -6913, -4084), (-8020, -1484, -1337)), 4, 5, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0074 : BasePool := (.leaf ⟨((-7265, -3760, -1180),
    (-3200, 7073, -2836), (2300, -2036, -7673)), 4, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0075 : BasePool := (.node gPool6p52_pool52_part_0073
    gPool6p52_pool52_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0076 : BasePool := (.node gPool6p52_pool52_part_0072
    gPool6p52_pool52_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0077 : BasePool := (.node gPool6p52_pool52_part_0069
    gPool6p52_pool52_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0078 : BasePool := (.leaf ⟨((-575, 8168, 1124), (8200,
    449,
    932), (860, 1180, -8135)), 4, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0079 : BasePool := (.leaf ⟨((-265,
    -5960, -5720), (8200, 503, -904), (1000, -5704, 5897)), 4, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0080 : BasePool := (.node gPool6p52_pool52_part_0078
    gPool6p52_pool52_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0081 : BasePool := (.leaf ⟨((265,
    -1000, -8200), (4120, 7127, -736), (7160, -4064, 727)), 4, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0082 : BasePool := (.leaf ⟨((-3629, 4522,
    -5890), (5510, -2755, -5510), (-4978, -6346, -1805)), 2, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0083 : BasePool := (.node gPool6p52_pool52_part_0081
    gPool6p52_pool52_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0084 : BasePool := (.node gPool6p52_pool52_part_0080
    gPool6p52_pool52_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0085 : BasePool := (.leaf ⟨((893, -874, 8170), (-4826,
    -6707, -190), (6650, -4750, -1235)), 2, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0086 : BasePool := (.leaf ⟨((2335, 3760, -6980), (-7280,
    -1865, -3440), (-3140, 7120, 2785)), 1, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0087 : BasePool := (.node gPool6p52_pool52_part_0085
    gPool6p52_pool52_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0088 : BasePool := (.leaf ⟨((-4255, -4540, -5440), (5060,
    2495, -6040), (4960, -6440, 1495)), 1, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0089 : BasePool := (.leaf ⟨((4749, 4050, -5418), (-6210,
    5235, -1530), (2682, 4950, 6051)), 0, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0090 : BasePool := (.node gPool6p52_pool52_part_0088
    gPool6p52_pool52_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0091 : BasePool := (.node gPool6p52_pool52_part_0087
    gPool6p52_pool52_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0092 : BasePool := (.node gPool6p52_pool52_part_0084
    gPool6p52_pool52_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0093 : BasePool := (.node gPool6p52_pool52_part_0077
    gPool6p52_pool52_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0094 : BasePool := (.leaf ⟨((1485, -2946, 7578), (-7470,
    2547, 2454), (-3210, -7290,
    -2205)), 0, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0095 : BasePool := (.leaf ⟨((-5545, -1040, 6040), (3760,
    5855, 4460), (-4840, 5740,
    -3455)), 4, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0096 : BasePool := (.node gPool6p52_pool52_part_0094
    gPool6p52_pool52_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0097 : BasePool := (.leaf ⟨((-6381, -4950, -1758),
    (-3210,
    1485, 7470), (-4158,
    6450, -3069)), 0, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0098 : BasePool := (.leaf ⟨((1827, 7914, 1530), (-7830,
    2115, -1590), (-1914, -1098,
    7965)), 0, 4, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0099 : BasePool := (.node gPool6p52_pool52_part_0097
    gPool6p52_pool52_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0100 : BasePool := (.node gPool6p52_pool52_part_0096
    gPool6p52_pool52_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0101 : BasePool := (.leaf ⟨((4169, -3520, -6208), (6208,
    5335, 1144),
    (3520, -5240, 5335)), 1, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0102 : BasePool := (.leaf ⟨((4255, -5060, 4960), (7076,
    3335, -2668), (-368,
    5620, 6049)), 1, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0103 : BasePool := (.node gPool6p52_pool52_part_0101
    gPool6p52_pool52_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0104 : BasePool := (.leaf ⟨((-4295, -2324, -6668), (-140,
    -7775, 2800),
    (-7060, 1568, 4001)), 1, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0105 : BasePool := (.leaf ⟨((2335, -1856, 7708), (-3760,
    6815, 2780), (-6980,
    -4292, 1081)), 1, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0106 : BasePool := (.node gPool6p52_pool52_part_0104
    gPool6p52_pool52_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0107 : BasePool := (.node gPool6p52_pool52_part_0103
    gPool6p52_pool52_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0108 : BasePool := (.node gPool6p52_pool52_part_0100
    gPool6p52_pool52_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0109 : BasePool := (.leaf ⟨((3167, -5440, 5356), (3760,
    -3935, -6220), (6644, 4820, 967)), 2, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0110 : BasePool := (.leaf ⟨((-2593, -4780, -6224),
    (-7540,
    3335,
    580), (2176, 5860, -5407)), 2, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0111 : BasePool := (.node gPool6p52_pool52_part_0109
    gPool6p52_pool52_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0112 : BasePool := (.leaf ⟨((-3935, -4820, -5440), (1868,
    -6649, 4540), (-7024, 932, 4255)), 2, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0113 : BasePool := (.leaf ⟨((-7585, -784, -3188), (640,
    -8225,
    500), (-3220, 212, 7609)), 2, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0114 : BasePool := (.node gPool6p52_pool52_part_0112
    gPool6p52_pool52_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0115 : BasePool := (.node gPool6p52_pool52_part_0111
    gPool6p52_pool52_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0116 : BasePool := (.leaf ⟨((385, -6380, 5240), (7660,
    2233, 2156), (-3080, 4756, 6017)), 2, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0117 : BasePool := (.leaf ⟨((-545, 8240, -340), (-8128,
    -479,
    1420), (1396, 428, 8135)), 4, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0118 : BasePool := (.node gPool6p52_pool52_part_0116
    gPool6p52_pool52_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0119 : BasePool := (.leaf ⟨((-5569, -4120, 4508), (5992,
    -4865,
    2956), (1180, 5260, 6265)), 1, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0120 : BasePool := (.leaf ⟨((2951, 2132, -7420), (6100,
    4225, 3640),
    (4732, -6776, -65)), 1, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0121 : BasePool := (.node gPool6p52_pool52_part_0119
    gPool6p52_pool52_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0122 : BasePool := (.node gPool6p52_pool52_part_0118
    gPool6p52_pool52_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0123 : BasePool := (.node gPool6p52_pool52_part_0115
    gPool6p52_pool52_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0124 : BasePool := (.node gPool6p52_pool52_part_0108
    gPool6p52_pool52_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0125 : BasePool := (.node gPool6p52_pool52_part_0093
    gPool6p52_pool52_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0126 : BasePool := (.node gPool6p52_pool52_part_0062
    gPool6p52_pool52_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0127 : BasePool := (.leaf ⟨((-3325, -1102, 7486), (4750,
    6061, 3002), (-5890, 5510, -1805)), 2, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0128 : BasePool := (.leaf ⟨((-5215, -6380, 640), (3860,
    -2465, 6880), (-5120, 4640, 4535)), 4, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0129 : BasePool := (.node gPool6p52_pool52_part_0127
    gPool6p52_pool52_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0130 : BasePool := (.leaf ⟨((1183, 4480, -6844), (2320,
    -6815, -4060), (-7844, -1340, -2233)), 2, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0131 : BasePool := (.leaf ⟨((6335, 4988, 1816), (-5180,
    5191, 3812), (1160, -4060, 7105)), 2, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0132 : BasePool := (.node gPool6p52_pool52_part_0130
    gPool6p52_pool52_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0133 : BasePool := (.node gPool6p52_pool52_part_0129
    gPool6p52_pool52_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0134 : BasePool := (.leaf ⟨((-2717, 7790, 494), (4750,
    1235,
    6650), (6194, 2470, -4883)), 4, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0135 : BasePool := (.leaf ⟨((4131, 6030, 3858), (-2670,
    -2835, 7290), (6642, -4890, 531)), 0, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0136 : BasePool := (.node gPool6p52_pool52_part_0134
    gPool6p52_pool52_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0137 : BasePool := (.leaf ⟨((1337, -8020, 1484), (-7060,
    -385, 4280), (-4084, -1960, -6913)), 1, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0138 : BasePool := (.leaf ⟨((4105, 1336, 7048), (-7160,
    265,
    4120), (440, -8152, 1289)), 1, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0139 : BasePool := (.node gPool6p52_pool52_part_0137
    gPool6p52_pool52_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0140 : BasePool := (.node gPool6p52_pool52_part_0136
    gPool6p52_pool52_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0141 : BasePool := (.node gPool6p52_pool52_part_0133
    gPool6p52_pool52_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0142 : BasePool := (.leaf ⟨((-185, 220, 8260), (-6020,
    -5663, 16), (5660, -6016, 287)), 1, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0143 : BasePool := (.leaf ⟨((5345, 5732, 2624), (-5060,
    1849, 6268), (3760, -5660, 4705)), 1, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0144 : BasePool := (.node gPool6p52_pool52_part_0142
    gPool6p52_pool52_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0145 : BasePool := (.leaf ⟨((-3455, -2156, -7192), (5740,
    4345, -4060), (4840, -6692, -319)), 2, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0146 : BasePool := (.leaf ⟨((-7895, 904, -2272), (2440,
    3415, -7120), (160, -7472, -3529)), 2, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0147 : BasePool := (.node gPool6p52_pool52_part_0145
    gPool6p52_pool52_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0148 : BasePool := (.node gPool6p52_pool52_part_0144
    gPool6p52_pool52_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0149 : BasePool := (.leaf ⟨((-6665, -4840, 680), (-4456,
    5545, -4208), (2008, -3760, -7081)), 4, 2,
    6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0150 : BasePool := (.leaf ⟨((4729, -6700, 1028), (6572,
    4225, -2696), (1660, 2360, 7745)), 4, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0151 : BasePool := (.node gPool6p52_pool52_part_0149
    gPool6p52_pool52_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0152 : BasePool := (.leaf ⟨((-4579, 6422, 2470), (-2470,
    1235, -7790), (-6422, -5054, 1235)), 2, 4, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0153 : BasePool := (.leaf ⟨((-1015, 8120, -1160), (-8200,
    -1033, -56), (-200, 1144, 8183)), 2, 6, 19,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0154 : BasePool := (.node gPool6p52_pool52_part_0152
    gPool6p52_pool52_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0155 : BasePool := (.node gPool6p52_pool52_part_0151
    gPool6p52_pool52_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0156 : BasePool := (.node gPool6p52_pool52_part_0148
    gPool6p52_pool52_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0157 : BasePool := (.node gPool6p52_pool52_part_0141
    gPool6p52_pool52_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0158 : BasePool := (.leaf ⟨((-3713, -7384, -20), (3016,
    -1537, 7540),
    (-6740, 3380, 3385)), 3, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0159 : BasePool := (.leaf ⟨((-3809, 2720, -6812), (-7312,
    -2015, 3284),
    (-580, 7540, 3335)), 3, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0160 : BasePool := (.node gPool6p52_pool52_part_0158
    gPool6p52_pool52_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0161 : BasePool := (.leaf ⟨((-4567, 6880, 344), (-6880,
    -4535, -640),
    (-344, -640, 8233)), 3, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0162 : BasePool := (.leaf ⟨((-4409, -5860, -3812), (388,
    -4705, 6784),
    (-6980, 3440, 2785)), 3, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0163 : BasePool := (.node gPool6p52_pool52_part_0161
    gPool6p52_pool52_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0164 : BasePool := (.node gPool6p52_pool52_part_0160
    gPool6p52_pool52_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0165 : BasePool := (.leaf ⟨((-1025, -8200, -140), (-5912,
    641, 5740), (-5684, 812, -5945)), 3, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0166 : BasePool := (.leaf ⟨((3935, -1460, -7120), (-6740,
    2297,
    -4196), (2720, 7804, -97)), 3, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0167 : BasePool := (.node gPool6p52_pool52_part_0165
    gPool6p52_pool52_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0168 : BasePool := (.leaf ⟨((1501, 2318, -7790), (1330,
    -7885,
    -2090), (-8018, -874, -1805)), 3, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0169 : BasePool := (.leaf ⟨((809, 1912, 8000), (6280,
    -5335,
    640),
    (5312, 6016, -1975)), 3, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0170 : BasePool := (.node gPool6p52_pool52_part_0168
    gPool6p52_pool52_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0171 : BasePool := (.node gPool6p52_pool52_part_0167
    gPool6p52_pool52_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0172 : BasePool := (.node gPool6p52_pool52_part_0164
    gPool6p52_pool52_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0173 : BasePool := (.leaf ⟨((7265, 3760, -1180),
    (3104, -3935, 6572), (2428, -6220, -4871)), 3, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0174 : BasePool := (.leaf ⟨((6583, -1856, 4640),
    (1856, 8033, 580), (-4640, 580, 6815)), 2, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0175 : BasePool := (.node gPool6p52_pool52_part_0173
    gPool6p52_pool52_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0176 : BasePool := (.leaf ⟨((4749, -2682, 6210),
    (5418, 6051, -1530), (-4050, 4950, 5235)), 0, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0177 : BasePool := (.leaf ⟨((7169, 3020, 2792), (-4108,
    4985, 5156), (200, -5860, 5825)), 1, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0178 : BasePool := (.node gPool6p52_pool52_part_0176
    gPool6p52_pool52_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0179 : BasePool := (.node gPool6p52_pool52_part_0175
    gPool6p52_pool52_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0180 : BasePool := (.leaf ⟨((-5281, -4780,
    -4192), (-692, -4985, 6556), (-6320, 4540, 2785)), 1, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0181 : BasePool := (.leaf ⟨((-4031, 5800,
    -4292), (4808, 5825, 3356), (5380, -860, -6215)), 1, 3, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0182 : BasePool := (.node gPool6p52_pool52_part_0180
    gPool6p52_pool52_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0183 : BasePool := (.leaf ⟨((1991,
    -4588, -6580), (4820, -4735, 4760), (-6412, -4984, 1535)), 1, 4, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0184 : BasePool := (.leaf ⟨((8183,
    1160, -56), (-200, 1015, -8200), (-1144, 8120, 1033)), 2, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0185 : BasePool := (.node gPool6p52_pool52_part_0183
    gPool6p52_pool52_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0186 : BasePool := (.node gPool6p52_pool52_part_0182
    gPool6p52_pool52_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0187 : BasePool := (.node gPool6p52_pool52_part_0179
    gPool6p52_pool52_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0188 : BasePool := (.node gPool6p52_pool52_part_0172
    gPool6p52_pool52_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0189 : BasePool := (.node gPool6p52_pool52_part_0157
    gPool6p52_pool52_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0190 : BasePool := (.leaf ⟨((5345, 1340, 6160), (-28,
    -8071,
    1780), (6304, -1172, -5215)), 2, 4,
    18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0191 : BasePool := (.leaf ⟨((3017, 5744, -5120), (-6256,
    5033, 1960), (4480, 3160, 6185)), 2, 4, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0192 : BasePool := (.node gPool6p52_pool52_part_0190
    gPool6p52_pool52_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0193 : BasePool := (.leaf ⟨((4865, -6440, 1780), (-424,
    -2495, -7868), (6668, 4540, -1799)), 4, 3,
    1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0194 : BasePool := (.leaf ⟨((-1495, 4960, -6440), (1568,
    6601, 4720), (7976, -368, -2135)), 4, 4, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0195 : BasePool := (.node gPool6p52_pool52_part_0193
    gPool6p52_pool52_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0196 : BasePool := (.node gPool6p52_pool52_part_0192
    gPool6p52_pool52_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0197 : BasePool := (.leaf ⟨((-5057, -1124, 6440), (476,
    8057, 1780), (-6520, 1460, -4865)),
    2, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0198 : BasePool := (.leaf ⟨((-265, 5720, 5960), (7160,
    -2815, 3020), (4120, 5260, -4865)), 1, 0, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0199 : BasePool := (.node gPool6p52_pool52_part_0197
    gPool6p52_pool52_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0200 : BasePool := (.leaf ⟨((-3655, 116, 7412), (-7060,
    2465, -3520), (-2260, -7888, -991)), 1, 6,
    12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0201 : BasePool := (.leaf ⟨((265, 1000, -8200), (-4120,
    7127, 736), (7160, 4064, 727)), 2, 5, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0202 : BasePool := (.node gPool6p52_pool52_part_0200
    gPool6p52_pool52_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0203 : BasePool := (.node gPool6p52_pool52_part_0199
    gPool6p52_pool52_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0204 : BasePool := (.node gPool6p52_pool52_part_0196
    gPool6p52_pool52_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0205 : BasePool := (.leaf ⟨((5921, -3380, 4672), (-4372,
    1735, 6796), (-3760, -7340, -545)),
    4, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0206 : BasePool := (.leaf ⟨((4985, -6100, -2500), (4780,
    5503, -3896), (4540, 904, 6847)), 1, 5,
    14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0207 : BasePool := (.node gPool6p52_pool52_part_0205
    gPool6p52_pool52_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0208 : BasePool := (.leaf ⟨((-5795, -5510, -2090), (190,
    2755, -7790), (5890, -5510, -1805)), 1,
    0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0209 : BasePool := (.leaf ⟨((-5575, -5860, -1700), (4796,
    -2785, -6128), (3772, -5120, 5279)), 2, 3, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0210 : BasePool := (.node gPool6p52_pool52_part_0208
    gPool6p52_pool52_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0211 : BasePool := (.node gPool6p52_pool52_part_0207
    gPool6p52_pool52_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0212 : BasePool := (.leaf ⟨((-5695, 3944, -4508), (1960,
    7105, 3740), (5660, 1508, -5831)),
    2, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0213 : BasePool := (.leaf ⟨((6497, -4796, 1760), (-2596,
    -647, 7820), (-4400, -6700, -2015)), 3, 4,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0214 : BasePool := (.node gPool6p52_pool52_part_0212
    gPool6p52_pool52_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0215 : BasePool := (.leaf ⟨((-7895, 1592, -1856), (-2360,
    -3319, 7192), (640, 7400, 3625)), 3,
    6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0216 : BasePool := (.leaf ⟨((4423, -5764, 3940), (164,
    -4577, -6880), (6980, 3760, -2335)), 3, 4, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0217 : BasePool := (.node gPool6p52_pool52_part_0215
    gPool6p52_pool52_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0218 : BasePool := (.node gPool6p52_pool52_part_0214
    gPool6p52_pool52_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0219 : BasePool := (.node gPool6p52_pool52_part_0211
    gPool6p52_pool52_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0220 : BasePool := (.node gPool6p52_pool52_part_0204
    gPool6p52_pool52_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0221 : BasePool := (.leaf ⟨((-8265, 0, 0), (0, 5985,
    -5700),
    (0, -5700,
    -5985)), 0, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0222 : BasePool := (.leaf ⟨((-7885, 2470, 190), (190,
    1235,
    -8170), (-2470, -7790,
    -1235)), 4, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0223 : BasePool := (.node gPool6p52_pool52_part_0221
    gPool6p52_pool52_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0224 : BasePool := (.leaf ⟨((6525, 522, 5046), (-2610,
    7395,
    2610), (-4350, -3654,
    6003)), 0, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0225 : BasePool := (.leaf ⟨((-2349, -7482, 2610), (1218,
    2349, 7830), (-7830, 2610, 435)),
    0, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0226 : BasePool := (.node gPool6p52_pool52_part_0224
    gPool6p52_pool52_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0227 : BasePool := (.node gPool6p52_pool52_part_0223
    gPool6p52_pool52_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0228 : BasePool := (.leaf ⟨((435, 7830, 2610), (-2610,
    -2349, 7482), (7830, -1218,
    2349)), 0, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0229 : BasePool := (.leaf ⟨((7315, 1330, -3610), (-2090,
    7885, -1330), (3230, 2090, 7315)),
    2, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0230 : BasePool := (.node gPool6p52_pool52_part_0228
    gPool6p52_pool52_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0231 : BasePool := (.leaf ⟨((855, 4560, 6840), (2736,
    6327,
    -4560), (-7752, 2736, -855)),
    0, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0232 : BasePool := (.leaf ⟨((-6327, 4560, -2736), (2736,
    -855, -7752), (-4560, -6840, -855)), 0, 2,
    0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0233 : BasePool := (.node gPool6p52_pool52_part_0231
    gPool6p52_pool52_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0234 : BasePool := (.node gPool6p52_pool52_part_0230
    gPool6p52_pool52_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0235 : BasePool := (.node gPool6p52_pool52_part_0227
    gPool6p52_pool52_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0236 : BasePool := (.leaf ⟨((-5945, 4060, 4060), (812,
    -5191, 6380), (5684, 4988,
    3335)), 1, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0237 : BasePool := (.leaf ⟨((6815, -580, -4640), (4292,
    4031, 5800), (1856, -7192, 3625)),
    2, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0238 : BasePool := (.node gPool6p52_pool52_part_0236
    gPool6p52_pool52_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0239 : BasePool := (.leaf ⟨((-2465, -7424, -2668), (4640,
    -3625, 5800), (-6380, 232,
    5249)), 2, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0240 : BasePool := (.leaf ⟨((-6815, -580, -4640), (580,
    8033, -1856), (4640, -1856, -6583)),
    3, 5, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0241 : BasePool := (.node gPool6p52_pool52_part_0239
    gPool6p52_pool52_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0242 : BasePool := (.node gPool6p52_pool52_part_0238
    gPool6p52_pool52_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0243 : BasePool := (.leaf ⟨((-3625, -7192, 1856), (5800,
    -4031, -4292), (4640,
    -580, 6815)), 1, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0244 : BasePool := (.leaf ⟨((8033, 1856, 580), (-1856,
    6583,
    4640), (580, -4640,
    6815)), 2, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0245 : BasePool := (.node gPool6p52_pool52_part_0243
    gPool6p52_pool52_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0246 : BasePool := (.leaf ⟨((1247, 5104, 6380), (-5104,
    -4553, 4640), (6380, -4640,
    2465)), 3, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0247 : BasePool := (.leaf ⟨((-7105, -1508, 3944), (-4060,
    319, -7192), (1160, -8120,
    -1015)), 3, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0248 : BasePool := (.node gPool6p52_pool52_part_0246
    gPool6p52_pool52_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0249 : BasePool := (.node gPool6p52_pool52_part_0245
    gPool6p52_pool52_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0250 : BasePool := (.node gPool6p52_pool52_part_0242
    gPool6p52_pool52_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0251 : BasePool := (.node gPool6p52_pool52_part_0235
    gPool6p52_pool52_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0252 : BasePool := (.node gPool6p52_pool52_part_0220
    gPool6p52_pool52_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0253 : BasePool := (.node gPool6p52_pool52_part_0189
    gPool6p52_pool52_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0254 : BasePool := (.node gPool6p52_pool52_part_0126
    gPool6p52_pool52_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0255 : BasePool := (.leaf ⟨((-5249, -5800, -2668), (232,
    -3625, 7424), (-6380, 4640, 2465)), 4, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0256 : BasePool := (.leaf ⟨((-5887, -1160, -5684),
    (-5800,
    1015, 5800), (-116, 8120, -1537)), 4, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0257 : BasePool := (.node gPool6p52_pool52_part_0255
    gPool6p52_pool52_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0258 : BasePool := (.leaf ⟨((5887, 5684, 1160), (116,
    1537,
    -8120), (-5800, 5800, 1015)), 4, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0259 : BasePool := (.leaf ⟨((2835, 7530, 1890), (-2670,
    2835, -7290), (-7290, 1890, 3405)), 0, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0260 : BasePool := (.node gPool6p52_pool52_part_0258
    gPool6p52_pool52_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0261 : BasePool := (.node gPool6p52_pool52_part_0257
    gPool6p52_pool52_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0262 : BasePool := (.leaf ⟨((6061, 5510, -1102), (4598,
    -5795, -3686), (-3230, 2090, -7315)), 4, 2, 0,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0263 : BasePool := (.leaf ⟨((-1805, -7486, 3002), (-5890,
    3325, 4750), (-5510, -1102, -6061)), 4, 5, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0264 : BasePool := (.node gPool6p52_pool52_part_0262
    gPool6p52_pool52_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0265 : BasePool := (.leaf ⟨((-4365, -3690, -5970), (6210,
    1245, -5310), (3270, -7290, 2115)), 0, 0,
    9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0266 : BasePool := (.leaf ⟨((2835, 4890, 6030), (-6510,
    4995, -990), (-4230, -4410, 5565)), 0, 0, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0267 : BasePool := (.node gPool6p52_pool52_part_0265
    gPool6p52_pool52_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0268 : BasePool := (.node gPool6p52_pool52_part_0264
    gPool6p52_pool52_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0269 : BasePool := (.node gPool6p52_pool52_part_0261
    gPool6p52_pool52_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0270 : BasePool := (.leaf ⟨((5565, 4410, 4230), (990,
    4995,
    -6510), (-6030, 4890,
    2835)), 0, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0271 : BasePool := (.leaf ⟨((-5795, 190, -5890), (-4978,
    -4579, 4750), (-3154, 6878,
    3325)), 2, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0272 : BasePool := (.node gPool6p52_pool52_part_0270
    gPool6p52_pool52_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0273 : BasePool := (.leaf ⟨((-5795, -5890, 190), (3154,
    -3325, -6878), (4978,
    -4750, 4579)), 3, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0274 : BasePool := (.leaf ⟨((575, -5800, -5860), (8200,
    1015, -200), (860, -5800,
    5825)), 1, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0275 : BasePool := (.node gPool6p52_pool52_part_0273
    gPool6p52_pool52_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0276 : BasePool := (.node gPool6p52_pool52_part_0272
    gPool6p52_pool52_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0277 : BasePool := (.leaf ⟨((2695, 7660, 1540), (3740,
    -2695, 6860), (6860,
    -1540, -4345)), 1, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0278 : BasePool := (.leaf ⟨((7895, -2440, -160), (-2360,
    -7745, 1660), (-640,
    -1540, -8095)), 1, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0279 : BasePool := (.node gPool6p52_pool52_part_0277
    gPool6p52_pool52_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0280 : BasePool := (.leaf ⟨((7745, -2440, -1540), (2360,
    7895, -640),
    (1660, 160, 8095)), 1, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0281 : BasePool := (.leaf ⟨((-1415, -6380, -5060), (5060,
    3335, -5620), (6380,
    -4060, 3335)), 1, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0282 : BasePool := (.node gPool6p52_pool52_part_0280
    gPool6p52_pool52_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0283 : BasePool := (.node gPool6p52_pool52_part_0279
    gPool6p52_pool52_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0284 : BasePool := (.node gPool6p52_pool52_part_0276
    gPool6p52_pool52_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0285 : BasePool := (.node gPool6p52_pool52_part_0269
    gPool6p52_pool52_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0286 : BasePool := (.leaf ⟨((7745, -1540, -2440),
    (1660, 8095, 160), (2360, -640, 7895)), 1, 0, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0287 : BasePool := (.leaf ⟨((-7465, -3520, -440), (1760,
    -2785, -7580), (3080, -6940, 3265)), 2, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0288 : BasePool := (.node gPool6p52_pool52_part_0286
    gPool6p52_pool52_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0289 : BasePool := (.leaf ⟨((8135, -1340, 580), (20,
    3385, 7540), (-1460, -7420, 3335)), 4, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0290 : BasePool := (.leaf ⟨((-8135, -580, 1340), (1460,
    -3335,
    7420), (20, 7540, 3385)), 4, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0291 : BasePool := (.node gPool6p52_pool52_part_0289
    gPool6p52_pool52_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0292 : BasePool := (.node gPool6p52_pool52_part_0288
    gPool6p52_pool52_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0293 : BasePool := (.leaf ⟨((3265, 7400, 1700), (5800,
    -3625, 4640), (4900, -640, -6625)), 4, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0294 : BasePool := (.leaf ⟨((-4735, -2540, 6280), (3220,
    -7585, -640), (5960, 2080, 5335)), 4, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0295 : BasePool := (.node gPool6p52_pool52_part_0293
    gPool6p52_pool52_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0296 : BasePool := (.leaf ⟨((-7415, 1960, -3080),
    (3080, -385, -7660), (-1960, -8020, -385)), 1, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0297 : BasePool := (.leaf ⟨((-6985, -400, 4400),
    (-4400, 1375, -6860), (-400, -8140, -1375)), 1, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0298 : BasePool := (.node gPool6p52_pool52_part_0296
    gPool6p52_pool52_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0299 : BasePool := (.node gPool6p52_pool52_part_0295
    gPool6p52_pool52_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0300 : BasePool := (.node gPool6p52_pool52_part_0292
    gPool6p52_pool52_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0301 : BasePool := (.leaf ⟨((-7105, 1160, 4060), (1960,
    7945, 1160), (-3740, 1960, -7105)), 2, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0302 : BasePool := (.leaf ⟨((6215,
    2540, -4820), (2020, -7865, -1540), (-5060, -20, -6535)), 2, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0303 : BasePool := (.node gPool6p52_pool52_part_0301
    gPool6p52_pool52_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0304 : BasePool := (.leaf ⟨((-3385, -20, -7540), (-1340,
    8135, 580), (7420, 1460, -3335)), 3, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0305 : BasePool := (.leaf ⟨((3335,
    7540, -580), (1820, -185, 8060), (7340, -3380, -1735)), 3, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0306 : BasePool := (.node gPool6p52_pool52_part_0304
    gPool6p52_pool52_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0307 : BasePool := (.node gPool6p52_pool52_part_0303
    gPool6p52_pool52_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0308 : BasePool := (.leaf ⟨((6215, -4820, 2540), (-5060,
    -6535, -20), (2020, -1540, -7865)), 3, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0309 : BasePool := (.leaf ⟨((3335, 580, 7540), (7340,
    1735,
    -3380), (-1820, 8060, 185)), 4, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0310 : BasePool := (.node gPool6p52_pool52_part_0308
    gPool6p52_pool52_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0311 : BasePool := (.leaf ⟨((-3335, -7540, -580), (-1820,
    185, 8060), (-7340, 3380, -1735)), 4, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0312 : BasePool := (.leaf ⟨((-7735, 2800, -800), (-2800,
    -7775, -140), (-800, 140, 8225)), 4, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0313 : BasePool := (.node gPool6p52_pool52_part_0311
    gPool6p52_pool52_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0314 : BasePool := (.node gPool6p52_pool52_part_0310
    gPool6p52_pool52_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0315 : BasePool := (.node gPool6p52_pool52_part_0307
    gPool6p52_pool52_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0316 : BasePool := (.node gPool6p52_pool52_part_0300
    gPool6p52_pool52_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0317 : BasePool := (.node gPool6p52_pool52_part_0285
    gPool6p52_pool52_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0318 : BasePool := (.leaf ⟨((1347, -90, 8154), (-3654,
    -7395, 522), (7290, -3690,
    -1245)), 0, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0319 : BasePool := (.leaf ⟨((-8109, 462, 1530), (-162,
    -8109, 1590), (1590, 1530, 7965)),
    0, 4, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0320 : BasePool := (.node gPool6p52_pool52_part_0318
    gPool6p52_pool52_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0321 : BasePool := (.leaf ⟨((-5085, -270, -6510), (-5970,
    3501, 4518), (2610, 7482,
    -2349)), 0, 5, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0322 : BasePool := (.leaf ⟨((-7465, 3080, 1760), (440,
    -3265, 7580), (3520, 6940, 2785)),
    1, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0323 : BasePool := (.node gPool6p52_pool52_part_0321
    gPool6p52_pool52_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0324 : BasePool := (.node gPool6p52_pool52_part_0320
    gPool6p52_pool52_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0325 : BasePool := (.leaf ⟨((-1865, -7280, 3440), (3760,
    2335, 6980), (-7120, 3140,
    2785)), 2, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0326 : BasePool := (.leaf ⟨((7415, -3640, 280), (280,
    -65,
    -8260), (3640, 7420, 65)), 2, 0,
    4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0327 : BasePool := (.node gPool6p52_pool52_part_0325
    gPool6p52_pool52_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0328 : BasePool := (.leaf ⟨((6215, 5060, 2020), (-4820,
    6535, -1540), (-2540, -20, 7865)), 2, 0,
    9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0329 : BasePool := (.leaf ⟨((-3455, 4840, -5740), (6040,
    5545, 1040), (4460, -3760, -5855)), 2, 0, 19,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0330 : BasePool := (.node gPool6p52_pool52_part_0328
    gPool6p52_pool52_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0331 : BasePool := (.node gPool6p52_pool52_part_0327
    gPool6p52_pool52_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0332 : BasePool := (.node gPool6p52_pool52_part_0324
    gPool6p52_pool52_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0333 : BasePool := (.leaf ⟨((5545, 3760, -4840), (1040,
    5855, 5740), (6040, -4460,
    3455)), 2, 0, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0334 : BasePool := (.leaf ⟨((5545, -4840, 3760), (6040,
    3455, -4460), (1040, 5740, 5855)),
    3, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0335 : BasePool := (.node gPool6p52_pool52_part_0333
    gPool6p52_pool52_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0336 : BasePool := (.leaf ⟨((-7465, 3520, 440), (-1760,
    -2785, -7580), (-3080, -6940,
    3265)), 3, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0337 : BasePool := (.leaf ⟨((-6051, -5418, 1530), (2682,
    -4749, -6210), (4950, -4050,
    5235)), 0, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0338 : BasePool := (.node gPool6p52_pool52_part_0336
    gPool6p52_pool52_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0339 : BasePool := (.node gPool6p52_pool52_part_0335
    gPool6p52_pool52_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0340 : BasePool := (.leaf ⟨((-1683, -594, -8070), (6510,
    -4995, -990),
    (-4806, -6558, 1485)), 0, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0341 : BasePool := (.leaf ⟨((7725, -1350, 2610), (2646,
    3,
    -7830), (1278,
    8154, 435)), 0, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0342 : BasePool := (.node gPool6p52_pool52_part_0340
    gPool6p52_pool52_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0343 : BasePool := (.leaf ⟨((8163, -990, 834), (-1266,
    -4995, 6462), (-270,
    -6510, -5085)), 0, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0344 : BasePool := (.leaf ⟨((4131, -90, 7158), (-7050,
    -1485, 4050), (1242, -8130,
    -819)), 0, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0345 : BasePool := (.node gPool6p52_pool52_part_0343
    gPool6p52_pool52_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0346 : BasePool := (.node gPool6p52_pool52_part_0342
    gPool6p52_pool52_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0347 : BasePool := (.node gPool6p52_pool52_part_0339
    gPool6p52_pool52_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0348 : BasePool := (.node gPool6p52_pool52_part_0332
    gPool6p52_pool52_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0349 : BasePool := (.leaf ⟨((7155, 2610, -3210), (-3858,
    6525, -3294), (1494, 4350, 6867)), 0, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0350 : BasePool := (.leaf ⟨((-6093, 3870, -4026), (3426,
    -2115,
    -7218), (-4410, -6990, -45)), 0, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0351 : BasePool := (.node gPool6p52_pool52_part_0349
    gPool6p52_pool52_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0352 : BasePool := (.leaf ⟨((-7875, 1110, 2250), (2502,
    2925,
    7314), (186, 7650, -3123)), 0, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0353 : BasePool := (.leaf ⟨((2349, 7830, 1218), (7050,
    -1485, -4050),
    (-3618, 2190, -7101)), 0, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0354 : BasePool := (.node gPool6p52_pool52_part_0352
    gPool6p52_pool52_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0355 : BasePool := (.node gPool6p52_pool52_part_0351
    gPool6p52_pool52_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0356 : BasePool := (.leaf ⟨((6045, 4410, -3510), (5382,
    -6045, 1674), (-1674, -3510, -7293)), 0, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0357 : BasePool := (.leaf ⟨((-5139, -5970, 2502), (5310,
    -5715, -2730), (3702, -90, 7389)), 0, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0358 : BasePool := (.node gPool6p52_pool52_part_0356
    gPool6p52_pool52_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0359 : BasePool := (.leaf ⟨((-1347, -3654, -7290),
    (-90, 7395, -3690), (8154, -522, -1245)), 0, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0360 : BasePool := (.leaf ⟨((-6525, -5046, 522), (1350,
    -2547, -7746), (4890, -6030, 2835)), 0, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0361 : BasePool := (.node gPool6p52_pool52_part_0359
    gPool6p52_pool52_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0362 : BasePool := (.node gPool6p52_pool52_part_0358
    gPool6p52_pool52_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0363 : BasePool := (.node gPool6p52_pool52_part_0355
    gPool6p52_pool52_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0364 : BasePool := (.leaf ⟨((-7875,
    2466, -462), (1650, 6237, 5166), (1890, 4830, -6435)), 0, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0365 : BasePool := (.leaf ⟨((-7875, -462,
    2466), (-1890, 6435, -4830), (-1650, -5166, -6237)), 0, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0366 : BasePool := (.node gPool6p52_pool52_part_0364
    gPool6p52_pool52_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0367 : BasePool := (.leaf ⟨((1985,
    -1960, 7780), (5480, 6185, 160), (-5860, 5120, 2785)), 2, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0368 : BasePool := (.leaf ⟨((-531, 4890,
    6642), (7290, -2835, 2670), (3858, 6030, -4131)), 0, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0369 : BasePool := (.node gPool6p52_pool52_part_0367
    gPool6p52_pool52_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0370 : BasePool := (.node gPool6p52_pool52_part_0366
    gPool6p52_pool52_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0371 : BasePool := (.leaf ⟨((-7587, 3270, -234), (-666,
    -2115, -7962), (-3210, -7290, 2205)), 0, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0372 : BasePool := (.leaf ⟨((-2643, -7650, 1674), (126,
    1725, 8082), (-7830, 2610, -435)), 0, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0373 : BasePool := (.node gPool6p52_pool52_part_0371
    gPool6p52_pool52_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0374 : BasePool := (.leaf ⟨((4077, 6930, 1914), (5214,
    -4365, 4698), (4950, -1110, -6525)), 0, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0375 : BasePool := (.leaf ⟨((6867,
    4230, -1806), (-294, -2835, -7758), (-4590, 6510, -2205)), 0, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0376 : BasePool := (.node gPool6p52_pool52_part_0374
    gPool6p52_pool52_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0377 : BasePool := (.node gPool6p52_pool52_part_0373
    gPool6p52_pool52_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0378 : BasePool := (.node gPool6p52_pool52_part_0370
    gPool6p52_pool52_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0379 : BasePool := (.node gPool6p52_pool52_part_0363
    gPool6p52_pool52_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0380 : BasePool := (.node gPool6p52_pool52_part_0348
    gPool6p52_pool52_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0381 : BasePool := (.node gPool6p52_pool52_part_0317
    gPool6p52_pool52_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0382 : BasePool := (.leaf ⟨((7587, 234, -3270), (3210,
    -2205, 7290), (-666, -7962,
    -2115)), 0, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0383 : BasePool := (.leaf ⟨((-7101, -4182, 630), (2682,
    -3501, 6990), (-3270, 6210,
    4365)), 0, 4, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0384 : BasePool := (.node gPool6p52_pool52_part_0382
    gPool6p52_pool52_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0385 : BasePool := (.leaf ⟨((-2835, 294, -7758), (-4230,
    6867, 1806), (6510, 4590,
    -2205)), 0, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0386 : BasePool := (.leaf ⟨((1485, 6450, 4950), (990,
    4851,
    -6618), (-8070, 1782, 99)),
    0, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0387 : BasePool := (.node gPool6p52_pool52_part_0385
    gPool6p52_pool52_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0388 : BasePool := (.node gPool6p52_pool52_part_0384
    gPool6p52_pool52_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0389 : BasePool := (.leaf ⟨((915, 2898, 7686), (-8190,
    915,
    630), (-630, -7686,
    2973)), 0, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0390 : BasePool := (.leaf ⟨((6909, -4230, -1638), (-4410,
    -5565, -4230), (1062, 4410,
    -6909)), 0, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0391 : BasePool := (.node gPool6p52_pool52_part_0389
    gPool6p52_pool52_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0392 : BasePool := (.leaf ⟨((7533, -1590, -3006), (2106,
    -3555, 7158), (-2670,
    -7290, -2835)), 0, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0393 : BasePool := (.leaf ⟨((-6003, 2610, 5046), (-354,
    7155, -4122), (-5670,
    -3210, -5085)), 0, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0394 : BasePool := (.node gPool6p52_pool52_part_0392
    gPool6p52_pool52_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0395 : BasePool := (.node gPool6p52_pool52_part_0391
    gPool6p52_pool52_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0396 : BasePool := (.node gPool6p52_pool52_part_0388
    gPool6p52_pool52_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0397 : BasePool := (.leaf ⟨((6723, -4614, 1350), (-4410,
    -4995, 4890), (-1914, -4698, -6525)), 0, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0398 : BasePool := (.leaf ⟨((-3385, 20, -7540), (-5132,
    6049,
    2320), (5524, 5632, -2465)), 1, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0399 : BasePool := (.node gPool6p52_pool52_part_0397
    gPool6p52_pool52_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0400 : BasePool := (.leaf ⟨((-3193, -6124, -4540),
    (-4876,
    -2143, 6320), (-5860, 5120, -2785)), 1, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0401 : BasePool := (.leaf ⟨((5303, -496, 6320), (-5104,
    4553,
    4640), (-3760, -6880, 2615)), 1, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0402 : BasePool := (.node gPool6p52_pool52_part_0400
    gPool6p52_pool52_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0403 : BasePool := (.node gPool6p52_pool52_part_0399
    gPool6p52_pool52_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0404 : BasePool := (.leaf ⟨((-3497, -6896, 2920),
    (-5104, 4553, 4640), (-5480, 160, -6185)), 1, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0405 : BasePool := (.leaf ⟨((7039, -2348, 3640), (-3500,
    -7175, 2140), (2552, -3364, -7105)), 1, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0406 : BasePool := (.node gPool6p52_pool52_part_0404
    gPool6p52_pool52_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0407 : BasePool := (.leaf ⟨((-5417, -1856, -5960),
    (-4544, 6583, 2080), (4280, 4640, -5335)), 1, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0408 : BasePool := (.leaf ⟨((-319, -7192, -4060),
    (-6920, -1985, 4060), (-4508, 3556, -5945)), 1, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0409 : BasePool := (.node gPool6p52_pool52_part_0407
    gPool6p52_pool52_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0410 : BasePool := (.node gPool6p52_pool52_part_0406
    gPool6p52_pool52_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0411 : BasePool := (.node gPool6p52_pool52_part_0403
    gPool6p52_pool52_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0412 : BasePool := (.node gPool6p52_pool52_part_0396
    gPool6p52_pool52_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0413 : BasePool := (.leaf ⟨((-3193, -4540, -6124), (5860,
    2785, -5120), (4876, -6320, 2143)), 1, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0414 : BasePool := (.leaf ⟨((-8105, 1240, -1040), (1576,
    7255, -3632), (368, -3760, -7351)), 1, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0415 : BasePool := (.node gPool6p52_pool52_part_0413
    gPool6p52_pool52_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0416 : BasePool := (.leaf ⟨((7039, 3640, -2348), (-2552,
    7105, 3364), (3500, -2140, 7175)), 1, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0417 : BasePool := (.leaf ⟨((-3071, -3080, -7028), (6328,
    3265, -4196), (4340, -6940, 1145)), 1, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0418 : BasePool := (.node gPool6p52_pool52_part_0416
    gPool6p52_pool52_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0419 : BasePool := (.node gPool6p52_pool52_part_0415
    gPool6p52_pool52_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0420 : BasePool := (.leaf ⟨((5417, 5960, 1856), (-4280,
    5335, -4640), (-4544, 2080, 6583)), 1, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0421 : BasePool := (.leaf ⟨((-319, -4060, -7192), (-4508,
    -5945, 3556), (-6920, 4060, -1985)), 1, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0422 : BasePool := (.node gPool6p52_pool52_part_0420
    gPool6p52_pool52_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0423 : BasePool := (.leaf ⟨((7351, -1040, -3632), (368,
    8105, -1576), (3760, 1240, 7255)), 1, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0424 : BasePool := (.leaf ⟨((3137, 7640, -316), (-7160,
    2815, -3020), (-2684, 1420, 7687)), 1, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0425 : BasePool := (.node gPool6p52_pool52_part_0423
    gPool6p52_pool52_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0426 : BasePool := (.node gPool6p52_pool52_part_0422
    gPool6p52_pool52_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0427 : BasePool := (.node gPool6p52_pool52_part_0419
    gPool6p52_pool52_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0428 : BasePool := (.leaf ⟨((8095, 640, 1540), (1424,
    -6625,
    -4732), (868, 4900, -6599)), 1,
    3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0429 : BasePool := (.leaf ⟨((1609, 6880, 4288), (-1312,
    4535, -6784), (-8000, 640, 1975)), 1, 3, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0430 : BasePool := (.node gPool6p52_pool52_part_0428
    gPool6p52_pool52_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0431 : BasePool := (.leaf ⟨((-8233, -640, 344), (-640,
    4535,
    -6880), (344, -6880, -4567)), 1, 3, 8,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0432 : BasePool := (.leaf ⟨((-3103, -4060, -6496),
    (-1540,
    -6535, 4820), (-7504, 3020, 1697)), 1, 3, 8,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0433 : BasePool := (.node gPool6p52_pool52_part_0431
    gPool6p52_pool52_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0434 : BasePool := (.node gPool6p52_pool52_part_0430
    gPool6p52_pool52_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0435 : BasePool := (.leaf ⟨((-5951, 2020, 5368), (-2332,
    6215, -4924), (-5240, -5060,
    -3905)), 1, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0436 : BasePool := (.leaf ⟨((-7721, 1120, 2728), (-2272,
    2615, -7504), (-1880, -7760,
    -2135)), 1, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0437 : BasePool := (.node gPool6p52_pool52_part_0435
    gPool6p52_pool52_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0438 : BasePool := (.leaf ⟨((4417, -1400, 6844), (-6920,
    -1985, 4060), (956,
    -7900, -2233)), 1, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0439 : BasePool := (.leaf ⟨((-1985, 4060, -6920), (3556,
    -5945, -4508), (-7192,
    -4060, -319)), 1, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0440 : BasePool := (.node gPool6p52_pool52_part_0438
    gPool6p52_pool52_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0441 : BasePool := (.node gPool6p52_pool52_part_0437
    gPool6p52_pool52_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0442 : BasePool := (.node gPool6p52_pool52_part_0434
    gPool6p52_pool52_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0443 : BasePool := (.node gPool6p52_pool52_part_0427
    gPool6p52_pool52_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0444 : BasePool := (.node gPool6p52_pool52_part_0412
    gPool6p52_pool52_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0445 : BasePool := (.leaf ⟨((-1865, -7280,
    -3440), (-7952, 1111, 1960), (-1264, 3752, -7255)), 1, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0446 : BasePool := (.leaf ⟨((1609, 4288, 6880),
    (-8000, 1975, 640), (-1312, -6784, 4535)), 1, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0447 : BasePool := (.node gPool6p52_pool52_part_0445
    gPool6p52_pool52_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0448 : BasePool := (.leaf ⟨((-3137, 316, -7640),
    (-2684, 7687, 1420), (7160, 3020, -2815)), 1, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0449 : BasePool := (.leaf ⟨((-3103, -6496, -4060),
    (7504, -1697, -3020), (1540, -4820, 6535)), 1, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0450 : BasePool := (.node gPool6p52_pool52_part_0448
    gPool6p52_pool52_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0451 : BasePool := (.node gPool6p52_pool52_part_0447
    gPool6p52_pool52_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0452 : BasePool := (.leaf ⟨((-6313,
    4784, 2360), (3184, 6313, -4280), (-4280, -2360, -6665)), 1, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0453 : BasePool := (.leaf ⟨((1343, 7976,
    1700), (-2024, -1343, 7900), (7900, -1700, 1735)), 1, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0454 : BasePool := (.node gPool6p52_pool52_part_0452
    gPool6p52_pool52_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0455 : BasePool := (.leaf ⟨((8233, 256,
    -680), (-256, -6217, -5440), (-680, 5440, -6185)), 1, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0456 : BasePool := (.leaf ⟨((-3671, -272,
    -7400), (-5200, 5975, 2360), (5272, 5704, -2825)), 1, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0457 : BasePool := (.node gPool6p52_pool52_part_0455
    gPool6p52_pool52_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0458 : BasePool := (.node gPool6p52_pool52_part_0454
    gPool6p52_pool52_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0459 : BasePool := (.node gPool6p52_pool52_part_0451
    gPool6p52_pool52_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0460 : BasePool := (.leaf ⟨((-4103, -5996, 3940), (-6796,
    4703, 80), (-2300, -3200, -7265)), 1, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0461 : BasePool := (.leaf ⟨((-7417, -2044, 3020), (-3644,
    4417, -5960), (-140, -6680, -4865)), 1, 4, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0462 : BasePool := (.node gPool6p52_pool52_part_0460
    gPool6p52_pool52_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0463 : BasePool := (.leaf ⟨((2815, -776, 7732), (7160,
    3455,
    -2260), (-3020, 7468, 1849)), 1, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0464 : BasePool := (.leaf ⟨((-6665, 4840, -680), (-680,
    -2057, -7976), (-4840, -6376, 2057)), 1, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0465 : BasePool := (.node gPool6p52_pool52_part_0463
    gPool6p52_pool52_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0466 : BasePool := (.node gPool6p52_pool52_part_0462
    gPool6p52_pool52_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0467 : BasePool := (.leaf ⟨((-7255, -1576, 3632), (-1240,
    8105, 1040), (-3760, 368, -7351)), 1, 5,
    3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0468 : BasePool := (.leaf ⟨((-6335, -4988, 1816), (5180,
    -5191, 3812), (-1160, 4060, 7105)), 1, 5, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0469 : BasePool := (.node gPool6p52_pool52_part_0467
    gPool6p52_pool52_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0470 : BasePool := (.leaf ⟨((-2785, -7120, 3140), (-3520,
    4127, 6236), (-6940, 764, -4423)), 1, 5, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0471 : BasePool := (.leaf ⟨((7615, -1532, 2824), (580,
    7801,
    2668), (-3160, -2260, 7295)), 1, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0472 : BasePool := (.node gPool6p52_pool52_part_0470
    gPool6p52_pool52_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0473 : BasePool := (.node gPool6p52_pool52_part_0469
    gPool6p52_pool52_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0474 : BasePool := (.node gPool6p52_pool52_part_0466
    gPool6p52_pool52_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0475 : BasePool := (.node gPool6p52_pool52_part_0459
    gPool6p52_pool52_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0476 : BasePool := (.leaf ⟨((-6185, -5480, 160), (-2920,
    3497, 6896), (-4640, 5104,
    -4553)), 1, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0477 : BasePool := (.leaf ⟨((7775, 2156, -1792), (140,
    -5575, -6100), (-2800, 5708,
    -5281)), 1, 5, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0478 : BasePool := (.node gPool6p52_pool52_part_0476
    gPool6p52_pool52_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0479 : BasePool := (.leaf ⟨((-7585, 2540, -2080), (1420,
    -2183, -7844), (-2960,
    -7556, 1567)), 1, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0480 : BasePool := (.leaf ⟨((-2785, 3812, -6784), (6980,
    4409, -388), (3440, -5860,
    -4705)), 1, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0481 : BasePool := (.node gPool6p52_pool52_part_0479
    gPool6p52_pool52_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0482 : BasePool := (.node gPool6p52_pool52_part_0478
    gPool6p52_pool52_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0483 : BasePool := (.leaf ⟨((7255, -3632, 1576), (-3760,
    -7351, 368),
    (1240, -1040, -8105)), 1, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0484 : BasePool := (.leaf ⟨((6335, -1816, 4988), (-1160,
    7105, 4060),
    (-5180, -3812, 5191)), 1, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0485 : BasePool := (.node gPool6p52_pool52_part_0483
    gPool6p52_pool52_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0486 : BasePool := (.leaf ⟨((7865, -2020, -1540), (1540,
    7777,
    -2336), (2020, 1936, 7777)), 1, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0487 : BasePool := (.leaf ⟨((1985, 7160, 3620), (-7400,
    193,
    3676),
    (3100, -4124, 6457)), 1, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0488 : BasePool := (.node gPool6p52_pool52_part_0486
    gPool6p52_pool52_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0489 : BasePool := (.node gPool6p52_pool52_part_0485
    gPool6p52_pool52_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0490 : BasePool := (.node gPool6p52_pool52_part_0482
    gPool6p52_pool52_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0491 : BasePool := (.leaf ⟨((7615, 2824, -1532),
    (-3160, 7295, -2260), (580, 2668, 7801)), 1, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0492 : BasePool := (.leaf ⟨((-7775, 1792, -2156), (2800,
    5281, -5708), (140, -6100, -5575)), 1, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0493 : BasePool := (.node gPool6p52_pool52_part_0491
    gPool6p52_pool52_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0494 : BasePool := (.leaf ⟨((-7585, -2080, 2540),
    (-2960, 1567, -7556), (1420, -7844, -2183)), 1, 6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0495 : BasePool := (.leaf ⟨((-2785, -6784, 3812),
    (3440, -4705, -5860), (6980, -388, 4409)), 1, 6, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0496 : BasePool := (.node gPool6p52_pool52_part_0494
    gPool6p52_pool52_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0497 : BasePool := (.node gPool6p52_pool52_part_0493
    gPool6p52_pool52_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0498 : BasePool := (.leaf ⟨((-5473,
    -3364, 5200), (-5564, -377, -6100), (2720, -7540, -2015)), 2, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0499 : BasePool := (.leaf ⟨((-71, -5828,
    -5860), (8060, -1345, 1240), (-1828, -5704, 5695)), 2, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0500 : BasePool := (.node gPool6p52_pool52_part_0498
    gPool6p52_pool52_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0501 : BasePool := (.leaf ⟨((-7489,
    2948, -1880), (580, -3335, -7540), (-3448, -6964, 2815)), 2, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0502 : BasePool := (.leaf ⟨((-7511,
    -3248, 1160), (-3440, 7255, -1960), (-248, -2264, -7945)), 2, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0503 : BasePool := (.node gPool6p52_pool52_part_0501
    gPool6p52_pool52_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0504 : BasePool := (.node gPool6p52_pool52_part_0500
    gPool6p52_pool52_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0505 : BasePool := (.node gPool6p52_pool52_part_0497
    gPool6p52_pool52_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0506 : BasePool := (.node gPool6p52_pool52_part_0490
    gPool6p52_pool52_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0507 : BasePool := (.node gPool6p52_pool52_part_0475
    gPool6p52_pool52_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0508 : BasePool := (.node gPool6p52_pool52_part_0444
    gPool6p52_pool52_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0509 : BasePool := (.node gPool6p52_pool52_part_0381
    gPool6p52_pool52_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p52_pool52_part_0510 : BasePool := (.node gPool6p52_pool52_part_0254
    gPool6p52_pool52_part_0509)

/-- Generated certificate root. -/
noncomputable def pool52 : BasePool := gPool6p52_pool52_part_0510

theorem pool52_ok : poolValid 19 29 dirs19 dirs29 pool52 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
