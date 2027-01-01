/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p61 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool61` for the quad geo pool6p61 case. -/
noncomputable abbrev gPool6p61_pool61_part_0000 : BasePool := (.leaf ⟨((4423, 1420, 6836), (6380,
    2465, -4640), (-2836, 7760, 223)), 2, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0001 : BasePool := (.leaf ⟨((-5953, 5060, -2696), (580,
    -3335,
    -7540), (-5704, -5620, 2047)), 2, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0002 : BasePool := (.node gPool6p61_pool61_part_0000
    gPool6p61_pool61_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0003 : BasePool := (.leaf ⟨((-4225, 6700, 2360), (748,
    -2311, 7900), (7064, 4252, 575)), 3, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0004 : BasePool := (.leaf ⟨((2689, 6152, -4820), (-6280,
    4735,
    2540), (4652, 2836, 6215)), 3, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0005 : BasePool := (.node gPool6p61_pool61_part_0003
    gPool6p61_pool61_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0006 : BasePool := (.node gPool6p61_pool61_part_0002
    gPool6p61_pool61_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0007 : BasePool := (.leaf ⟨((545, -8240, -340), (3616,
    545, -7412), (7412, 340, 3641)), 3, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0008 : BasePool := (.leaf ⟨((-7807, -1400, 2324), (1960,
    1985,
    7780), (-1876, 7900, -1543)), 3, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0009 : BasePool := (.node gPool6p61_pool61_part_0007
    gPool6p61_pool61_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0010 : BasePool := (.leaf ⟨((-4423, 3940, -5764), (6980,
    2335, -3760), (-164, -6880, -4577)), 3, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0011 : BasePool := (.leaf ⟨((-6535, 1660, -4780), (1436,
    8095,
    848), (4852, -160, -6689)), 3, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0012 : BasePool := (.node gPool6p61_pool61_part_0010
    gPool6p61_pool61_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0013 : BasePool := (.node gPool6p61_pool61_part_0009
    gPool6p61_pool61_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0014 : BasePool := (.node gPool6p61_pool61_part_0006
    gPool6p61_pool61_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0015 : BasePool := (.leaf ⟨((-7735, -1040,
    2720), (16, -7735, -2912), (2912, -2720, 7241)), 3, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0016 : BasePool := (.leaf ⟨((-3199, -6680, 3668),
    (4568, -4865, -4876), (6100, 140, 5575)), 3, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0017 : BasePool := (.node gPool6p61_pool61_part_0015
    gPool6p61_pool61_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0018 : BasePool := (.leaf ⟨((6497, -1760, 4796),
    (-4400, 2015, 6700), (-2596, -7820, 647)), 3, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0019 : BasePool := (.leaf ⟨((5407, 6224, 580), (-2176,
    2593, -7540), (-5860, 4780, 3335)), 3, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0020 : BasePool := (.node gPool6p61_pool61_part_0018
    gPool6p61_pool61_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0021 : BasePool := (.node gPool6p61_pool61_part_0017
    gPool6p61_pool61_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0022 : BasePool := (.leaf ⟨((4423, 6836, 1420),
    (2836, -223, -7760), (-6380, 4640, -2465)), 3, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0023 : BasePool := (.leaf ⟨((2465, -6380, -4640),
    (3188, -3641, 6700), (-7216, -3788, 1375)), 4, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0024 : BasePool := (.node gPool6p61_pool61_part_0022
    gPool6p61_pool61_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0025 : BasePool := (.leaf ⟨((1705, -3760,
    7160), (7888, -841, -2320), (1784, 7312, 3415)), 4, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0026 : BasePool := (.leaf ⟨((4703, 6304, -2540),
    (4304, -5153, -4820), (-5260, 1420, -6215)), 4, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0027 : BasePool := (.node gPool6p61_pool61_part_0025
    gPool6p61_pool61_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0028 : BasePool := (.node gPool6p61_pool61_part_0024
    gPool6p61_pool61_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0029 : BasePool := (.node gPool6p61_pool61_part_0021
    gPool6p61_pool61_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0030 : BasePool := (.node gPool6p61_pool61_part_0014
    gPool6p61_pool61_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0031 : BasePool := (.leaf ⟨((-4703, 2540, -6304), (5260,
    6215, -1420), (4304, -4820, -5153)), 4, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0032 : BasePool := (.leaf ⟨((-5215, 6160, 1780), (6304,
    5345, -28), (-1172, 1340, -8071)), 4, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0033 : BasePool := (.node gPool6p61_pool61_part_0031
    gPool6p61_pool61_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0034 : BasePool := (.leaf ⟨((2785, -160, -7780), (1616,
    8095, 412), (7612, -1660, 2759)), 4, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0035 : BasePool := (.leaf ⟨((-3641, -6700, 3188), (-3788,
    -1375, -7216), (6380, -4640, -2465)), 4, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0036 : BasePool := (.node gPool6p61_pool61_part_0034
    gPool6p61_pool61_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0037 : BasePool := (.node gPool6p61_pool61_part_0033
    gPool6p61_pool61_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0038 : BasePool := (.leaf ⟨((-3647, -5080, -5404), (2440,
    4865, -6220), (7004, -4340, -647)), 4, 3, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0039 : BasePool := (.leaf ⟨((2425, -5860, 5300), (-6236,
    1985, 5048), (-4852, -5480, -3839)), 4, 3, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0040 : BasePool := (.node gPool6p61_pool61_part_0038
    gPool6p61_pool61_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0041 : BasePool := (.leaf ⟨((-3641, 3188, -6700), (-6380,
    2465, 4640), (3788, 7216, 1375)), 4, 4, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0042 : BasePool := (.leaf ⟨((6569, 5008, 280), (-4400,
    5975,
    -3640), (-2408, 2744, 7415)), 4, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0043 : BasePool := (.node gPool6p61_pool61_part_0041
    gPool6p61_pool61_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0044 : BasePool := (.node gPool6p61_pool61_part_0040
    gPool6p61_pool61_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0045 : BasePool := (.node gPool6p61_pool61_part_0037
    gPool6p61_pool61_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0046 : BasePool := (.leaf ⟨((2495, 6040, -5060), (232,
    5249,
    6380), (7876, -2068, 1415)), 4,
    4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0047 : BasePool := (.leaf ⟨((-5047, 6496, -800), (6304,
    4553, -2800), (-1760, -2320, -7735)), 4, 4, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0048 : BasePool := (.node gPool6p61_pool61_part_0046
    gPool6p61_pool61_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0049 : BasePool := (.leaf ⟨((-2425, -5300, 5860), (4852,
    3839, 5480), (-6236, 5048, 1985)), 4, 4, 19,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0050 : BasePool := (.leaf ⟨((1015, -1160, 8120), (-5080,
    6335, 1540), (-6440, -5180, 65)), 2, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0051 : BasePool := (.node gPool6p61_pool61_part_0049
    gPool6p61_pool61_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0052 : BasePool := (.node gPool6p61_pool61_part_0048
    gPool6p61_pool61_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0053 : BasePool := (.leaf ⟨((-435, -7830, -2610), (-1674,
    2643, -7650), (8082, 126, -1725)), 0, 1,
    8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0054 : BasePool := (.leaf ⟨((-3069, -7470, 1758), (6450,
    -1485, 4950), (-4158, 3210, 6381)), 0, 2, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0055 : BasePool := (.node gPool6p61_pool61_part_0053
    gPool6p61_pool61_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0056 : BasePool := (.leaf ⟨((-1079, 8128, -1040), (-5440,
    -1495, -6040), (-6128, -104, 5545)), 1, 1,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0057 : BasePool := (.leaf ⟨((6401, -5032, -1420), (1000,
    -1025, 8140), (-5132, -6476, -185)), 1, 1, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0058 : BasePool := (.node gPool6p61_pool61_part_0056
    gPool6p61_pool61_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0059 : BasePool := (.node gPool6p61_pool61_part_0055
    gPool6p61_pool61_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0060 : BasePool := (.node gPool6p61_pool61_part_0052
    gPool6p61_pool61_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0061 : BasePool := (.node gPool6p61_pool61_part_0045
    gPool6p61_pool61_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0062 : BasePool := (.node gPool6p61_pool61_part_0030
    gPool6p61_pool61_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0063 : BasePool := (.leaf ⟨((-1079, -1040, 8128), (6128,
    -5545,
    104), (5440, 6040, 1495)), 1, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0064 : BasePool := (.leaf ⟨((-6559, -640, 4988), (4688,
    -3745, 5684),
    (1820, 7340, 3335)), 1, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0065 : BasePool := (.node gPool6p61_pool61_part_0063
    gPool6p61_pool61_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0066 : BasePool := (.leaf ⟨((-319, 4060, -7192), (-6692,
    -4345,
    -2156), (-4840, 5740, 3455)), 3, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0067 : BasePool := (.leaf ⟨((4541, 6650, 1862), (1862,
    -3325, 7334),
    (6650, -3610, -3325)), 1, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0068 : BasePool := (.node gPool6p61_pool61_part_0066
    gPool6p61_pool61_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0069 : BasePool := (.node gPool6p61_pool61_part_0065
    gPool6p61_pool61_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0070 : BasePool := (.leaf ⟨((7315, -3230, -2090), (1102,
    6061, -5510), (3686, 4598, 5795)), 1, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0071 : BasePool := (.leaf ⟨((7315, -2090, -3230), (-3686,
    -5795,
    -4598), (-1102, 5510, -6061)), 1, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0072 : BasePool := (.node gPool6p61_pool61_part_0070
    gPool6p61_pool61_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0073 : BasePool := (.leaf ⟨((-7875, 1110, -2250), (2502,
    2925, -7314), (-186, -7650, -3123)), 0, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0074 : BasePool := (.leaf ⟨((-6093, 4026, 3870), (4410,
    -45,
    6990), (3426, 7218, -2115)), 0, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0075 : BasePool := (.node gPool6p61_pool61_part_0073
    gPool6p61_pool61_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0076 : BasePool := (.node gPool6p61_pool61_part_0072
    gPool6p61_pool61_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0077 : BasePool := (.node gPool6p61_pool61_part_0069
    gPool6p61_pool61_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0078 : BasePool := (.leaf ⟨((-4995, -4890,
    -4410), (4698, -6525, 1914), (-4614, -1350, 6723)), 0, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0079 : BasePool := (.leaf ⟨((6237, 4830, 2466),
    (5166, -6435, -462), (1650, 1890, -7875)), 0, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0080 : BasePool := (.node gPool6p61_pool61_part_0078
    gPool6p61_pool61_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0081 : BasePool := (.leaf ⟨((-2979, -6930,
    -3378), (5970, -4365, 3690), (-4878, -1110, 6579)), 0, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0082 : BasePool := (.leaf ⟨((-5945, 4060,
    4060), (-4676, -6815, -32), (3332, -2320, 7199)), 1, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0083 : BasePool := (.node gPool6p61_pool61_part_0081
    gPool6p61_pool61_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0084 : BasePool := (.node gPool6p61_pool61_part_0080
    gPool6p61_pool61_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0085 : BasePool := (.leaf ⟨((5767, 5860, 844), (-3100,
    1985,
    7400), (5044, -5480, 3583)), 1, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0086 : BasePool := (.leaf ⟨((2425,
    7900, -140), (-1508, 319, -8120), (-7756, 2408, 1535)), 1, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0087 : BasePool := (.node gPool6p61_pool61_part_0085
    gPool6p61_pool61_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0088 : BasePool := (.leaf ⟨((3679,
    4672, -5740), (2320, -6815, -4060), (-7028, 196, -4345)), 2, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0089 : BasePool := (.leaf ⟨((6601, 1568,
    -4720), (4960, -1495, 6440), (368, -7976, -2135)), 4, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0090 : BasePool := (.node gPool6p61_pool61_part_0088
    gPool6p61_pool61_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0091 : BasePool := (.node gPool6p61_pool61_part_0087
    gPool6p61_pool61_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0092 : BasePool := (.node gPool6p61_pool61_part_0084
    gPool6p61_pool61_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0093 : BasePool := (.node gPool6p61_pool61_part_0077
    gPool6p61_pool61_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0094 : BasePool := (.leaf ⟨((7361, 3748, 280), (220, 185,
    -8260), (-3752, 7364, 65)), 4, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0095 : BasePool := (.leaf ⟨((-2335, -7280, -3140),
    (-3328,
    3871, -6500), (7196, -572, -4025)), 4, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0096 : BasePool := (.node gPool6p61_pool61_part_0094
    gPool6p61_pool61_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0097 : BasePool := (.leaf ⟨((-5825, -5860, 200), (-5156,
    4985, -4108), (2792, -3020, -7169)), 4, 2, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0098 : BasePool := (.leaf ⟨((-6601, 4720, -1568), (-368,
    2135, 7976), (4960, 6440, -1495)), 4, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0099 : BasePool := (.node gPool6p61_pool61_part_0097
    gPool6p61_pool61_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0100 : BasePool := (.node gPool6p61_pool61_part_0096
    gPool6p61_pool61_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0101 : BasePool := (.leaf ⟨((-7127, -640, 4136), (3520,
    -5335, 5240), (2264, 6280, 4873)), 4, 3,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0102 : BasePool := (.leaf ⟨((-5729, -5440, -2428),
    (-1072,
    4255, -7004), (5860, -4540, -3655)), 4, 3, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0103 : BasePool := (.node gPool6p61_pool61_part_0101
    gPool6p61_pool61_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0104 : BasePool := (.leaf ⟨((-2135, -2320, 7640), (3152,
    -7511, -1400), (7336, 2552, 2825)), 4, 4,
    10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0105 : BasePool := (.leaf ⟨((-3487, -6884, -2960), (5884,
    -4537, 3620), (-4640, -580, 6815)), 4, 4, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0106 : BasePool := (.node gPool6p61_pool61_part_0104
    gPool6p61_pool61_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0107 : BasePool := (.node gPool6p61_pool61_part_0103
    gPool6p61_pool61_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0108 : BasePool := (.node gPool6p61_pool61_part_0100
    gPool6p61_pool61_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0109 : BasePool := (.leaf ⟨((5729, 2428, 5440), (-5860,
    3655, 4540), (-1072, -7004,
    4255)), 4, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0110 : BasePool := (.leaf ⟨((1015, 8120, -1160), (-7192,
    319, -4060), (-3944, 1508,
    7105)), 3, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0111 : BasePool := (.node gPool6p61_pool61_part_0109
    gPool6p61_pool61_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0112 : BasePool := (.leaf ⟨((-2755, 5510, 5510), (-6118,
    -5149, 2090), (4826,
    -3382, 5795)), 1, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0113 : BasePool := (.leaf ⟨((-4345, -6860, 1540), (1540,
    -2695, -7660), (6860,
    -3740, 2695)), 4, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0114 : BasePool := (.node gPool6p61_pool61_part_0112
    gPool6p61_pool61_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0115 : BasePool := (.node gPool6p61_pool61_part_0111
    gPool6p61_pool61_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0116 : BasePool := (.leaf ⟨((-6381, 3210, -4158), (-4950,
    -1485,
    6450), (1758, 7470, 3069)), 0, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0117 : BasePool := (.leaf ⟨((5715, -2610, 5370), (-4722,
    -6525, 1854),
    (3654, -4350, -6003)), 0, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0118 : BasePool := (.node gPool6p61_pool61_part_0116
    gPool6p61_pool61_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0119 : BasePool := (.leaf ⟨((-6905, -4340, -1340), (3052,
    -6239,
    4480), (-3364, 3248, 6815)), 1, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0120 : BasePool := (.leaf ⟨((3745, 7360, -340), (-6256,
    2975, -4508),
    (-3892, 2300, 6919)), 2, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0121 : BasePool := (.node gPool6p61_pool61_part_0119
    gPool6p61_pool61_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0122 : BasePool := (.node gPool6p61_pool61_part_0118
    gPool6p61_pool61_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0123 : BasePool := (.node gPool6p61_pool61_part_0115
    gPool6p61_pool61_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0124 : BasePool := (.node gPool6p61_pool61_part_0108
    gPool6p61_pool61_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0125 : BasePool := (.node gPool6p61_pool61_part_0093
    gPool6p61_pool61_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0126 : BasePool := (.node gPool6p61_pool61_part_0062
    gPool6p61_pool61_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0127 : BasePool := (.leaf ⟨((2041, 580, 7988), (4388,
    6815,
    -1616), (-6700, 4640, 1375)), 2, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0128 : BasePool := (.leaf ⟨((-1543,
    7780, -2324), (7900, 1985, 1400), (1876, -1960, -7807)), 4, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0129 : BasePool := (.node gPool6p61_pool61_part_0127
    gPool6p61_pool61_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0130 : BasePool := (.leaf ⟨((-3357, -4626, 5970), (4350,
    -6525, -2610), (6174, 2082, 5085)), 0, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0131 : BasePool := (.leaf ⟨((1805, -5510, 5890), (3002,
    6061, 4750), (-7486, 1102, 3325)), 4, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0132 : BasePool := (.node gPool6p61_pool61_part_0130
    gPool6p61_pool61_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0133 : BasePool := (.node gPool6p61_pool61_part_0129
    gPool6p61_pool61_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0134 : BasePool := (.leaf ⟨((-5715, -5370, 2610), (-3654,
    6003, 4350), (-4722, 1854, -6525)), 0, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0135 : BasePool := (.leaf ⟨((-6905, -1340, -4340), (3364,
    -6815, -3248), (-3052, -4480, 6239)), 1, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0136 : BasePool := (.node gPool6p61_pool61_part_0134
    gPool6p61_pool61_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0137 : BasePool := (.leaf ⟨((3745, -340, 7360), (-3892,
    6919, 2300), (-6256, -4508, 2975)), 3, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0138 : BasePool := (.leaf ⟨((-1735, -3380, 7340), (-4372,
    -5921, -3760), (6796, -4672, -545)), 3, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0139 : BasePool := (.node gPool6p61_pool61_part_0137
    gPool6p61_pool61_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0140 : BasePool := (.node gPool6p61_pool61_part_0136
    gPool6p61_pool61_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0141 : BasePool := (.node gPool6p61_pool61_part_0133
    gPool6p61_pool61_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0142 : BasePool := (.leaf ⟨((-1961, 5552, 5800), (-6320,
    2615, -4640), (-4952, -5536,
    3625)), 3, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0143 : BasePool := (.leaf ⟨((1543, 2324, -7780), (1876,
    -7807, -1960), (-7900, -1400,
    -1985)), 4, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0144 : BasePool := (.node gPool6p61_pool61_part_0142
    gPool6p61_pool61_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0145 : BasePool := (.leaf ⟨((-6535, 5060, 20), (4820,
    6215,
    2540), (1540, 2020,
    -7865)), 1, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0146 : BasePool := (.leaf ⟨((1725, -7650, 2610), (7794,
    867,
    -2610), (2142, 3006, 7395)),
    0, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0147 : BasePool := (.node gPool6p61_pool61_part_0145
    gPool6p61_pool61_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0148 : BasePool := (.node gPool6p61_pool61_part_0144
    gPool6p61_pool61_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0149 : BasePool := (.leaf ⟨((6435, -4410, 2730), (4998,
    6435, -1386), (-1386, 2730,
    7677)), 0, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0150 : BasePool := (.leaf ⟨((2115, 1590, 7830), (-7290,
    3699, 1218), (-3270, -7218, 2349)),
    0, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0151 : BasePool := (.node gPool6p61_pool61_part_0149
    gPool6p61_pool61_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0152 : BasePool := (.leaf ⟨((7175, -2140, 3500), (-140,
    -7175, -4100), (4100, 3500, -6265)),
    1, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0153 : BasePool := (.leaf ⟨((-575, 7900, -2360), (3100,
    -1985, -7400), (-7640, -1400, -2825)), 1, 0,
    12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0154 : BasePool := (.node gPool6p61_pool61_part_0152
    gPool6p61_pool61_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0155 : BasePool := (.node gPool6p61_pool61_part_0151
    gPool6p61_pool61_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0156 : BasePool := (.node gPool6p61_pool61_part_0148
    gPool6p61_pool61_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0157 : BasePool := (.node gPool6p61_pool61_part_0141
    gPool6p61_pool61_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0158 : BasePool := (.leaf ⟨((-6905, 2260, -3940), (4540,
    3655, -5860),
    (140, -7060, -4295)), 2, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0159 : BasePool := (.leaf ⟨((-1485, 4806, -6558), (8070,
    1683, -594), (990,
    -6510, -4995)), 0, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0160 : BasePool := (.node gPool6p61_pool61_part_0158
    gPool6p61_pool61_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0161 : BasePool := (.leaf ⟨((-2115, -7794, -1758),
    (-5970,
    333, 5706),
    (-5310, 2730, -5715)), 0, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0162 : BasePool := (.leaf ⟨((-2759, 6388, -4460), (-7340,
    -545, 3760),
    (2612, 5216, 5855)), 1, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0163 : BasePool := (.node gPool6p61_pool61_part_0161
    gPool6p61_pool61_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0164 : BasePool := (.node gPool6p61_pool61_part_0160
    gPool6p61_pool61_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0165 : BasePool := (.leaf ⟨((1207, 8176, -80), (2576,
    -457,
    -7840), (-7760, 1120, -2615)), 1, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0166 : BasePool := (.leaf ⟨((8071, 28, 1780), (-1340,
    -5345,
    6160),
    (1172, -6304, -5215)), 1, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0167 : BasePool := (.node gPool6p61_pool61_part_0165
    gPool6p61_pool61_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0168 : BasePool := (.leaf ⟨((-4031, 580, 7192), (892,
    -8135,
    1156),
    (7160, 1340, 3905)), 1, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0169 : BasePool := (.leaf ⟨((385, -5240, -6380), (3080,
    6017, -4756), (7660,
    -2156, 2233)), 1, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0170 : BasePool := (.node gPool6p61_pool61_part_0168
    gPool6p61_pool61_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0171 : BasePool := (.node gPool6p61_pool61_part_0167
    gPool6p61_pool61_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0172 : BasePool := (.node gPool6p61_pool61_part_0164
    gPool6p61_pool61_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0173 : BasePool := (.leaf ⟨((3961, -3452, 6380), (1700,
    -6625, -4640), (7052, 3536, -2465)), 2, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0174 : BasePool := (.leaf ⟨((5921, -2272, -5300), (3440,
    -4705, 5860), (-4628, -6404, -2425)), 2, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0175 : BasePool := (.node gPool6p61_pool61_part_0173
    gPool6p61_pool61_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0176 : BasePool := (.leaf ⟨((2425, -5300, -5860),
    (-4852, 3839, -5480), (6236, 5048, -1985)), 2, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0177 : BasePool := (.leaf ⟨((-6815, 580, 4640), (1828,
    7879, 1700), (-4304, 2428, -6625)), 2, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0178 : BasePool := (.node gPool6p61_pool61_part_0176
    gPool6p61_pool61_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0179 : BasePool := (.node gPool6p61_pool61_part_0175
    gPool6p61_pool61_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0180 : BasePool := (.leaf ⟨((2807, 6680,
    3976), (-5800, -1015, 5800), (5176, -4760, 4343)), 2, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0181 : BasePool := (.leaf ⟨((575, -5860, 5800),
    (7076, 3335, 2668), (-4232, 4780, 5249)), 2, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0182 : BasePool := (.node gPool6p61_pool61_part_0180
    gPool6p61_pool61_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0183 : BasePool := (.leaf ⟨((385, 7060, 4280),
    (-364, 4295, -7052), (-8248, 140, 511)), 2, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0184 : BasePool := (.leaf ⟨((-7337, 2320, -3016), (-400,
    -6985, -4400), (-3784, -3760, 6313)), 2, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0185 : BasePool := (.node gPool6p61_pool61_part_0183
    gPool6p61_pool61_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0186 : BasePool := (.node gPool6p61_pool61_part_0182
    gPool6p61_pool61_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0187 : BasePool := (.node gPool6p61_pool61_part_0179
    gPool6p61_pool61_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0188 : BasePool := (.node gPool6p61_pool61_part_0172
    gPool6p61_pool61_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0189 : BasePool := (.node gPool6p61_pool61_part_0157
    gPool6p61_pool61_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0190 : BasePool := (.leaf ⟨((-4985, 4780, -4540), (6100,
    5503, -904), (2500, -3896, -6847)), 2, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0191 : BasePool := (.leaf ⟨((1145, -860, -8140), (-8156,
    575, -1208), (692, 8200, -769)), 3, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0192 : BasePool := (.node gPool6p61_pool61_part_0190
    gPool6p61_pool61_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0193 : BasePool := (.leaf ⟨((6215, 2020, -5060), (-2332,
    -5951, -5240), (-4924, 5368, -3905)), 4, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0194 : BasePool := (.leaf ⟨((6329, -1628, -5060), (-5060,
    -4255, -4960), (-1628, 6896, -4255)), 4, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0195 : BasePool := (.node gPool6p61_pool61_part_0193
    gPool6p61_pool61_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0196 : BasePool := (.node gPool6p61_pool61_part_0192
    gPool6p61_pool61_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0197 : BasePool := (.leaf ⟨((6089, 5200, -2048), (-5552,
    5975, -1336), (640, 2360, 7895)), 4, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0198 : BasePool := (.leaf ⟨((-599, 8240, -232), (-3632,
    -55,
    7424), (7400, 640, 3625)), 4, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0199 : BasePool := (.node gPool6p61_pool61_part_0197
    gPool6p61_pool61_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0200 : BasePool := (.leaf ⟨((7265, -3200, -2300), (-3760,
    -7073, -2036), (-1180, 2836, -7673)), 4, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0201 : BasePool := (.leaf ⟨((435, 6786, -4698), (-7830,
    1827, 1914), (2610, 4350, 6525)), 0, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0202 : BasePool := (.node gPool6p61_pool61_part_0200
    gPool6p61_pool61_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0203 : BasePool := (.node gPool6p61_pool61_part_0199
    gPool6p61_pool61_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0204 : BasePool := (.node gPool6p61_pool61_part_0196
    gPool6p61_pool61_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0205 : BasePool := (.leaf ⟨((-2015, 6100, -5200), (6700,
    4225, 2360), (4400, -3640, -5975)), 2, 0,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0206 : BasePool := (.leaf ⟨((1485, -990, 8070), (6450,
    -4851, -1782), (4950, 6618, -99)), 0, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0207 : BasePool := (.node gPool6p61_pool61_part_0205
    gPool6p61_pool61_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0208 : BasePool := (.leaf ⟨((5575, -2156, 5708), (-140,
    -7775, -2800), (6100, 1792, -5281)), 2, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0209 : BasePool := (.leaf ⟨((1705, -6160, 5240), (-7984,
    -2135, 88), (1288, -5080, -6391)), 4, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0210 : BasePool := (.node gPool6p61_pool61_part_0208
    gPool6p61_pool61_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0211 : BasePool := (.node gPool6p61_pool61_part_0207
    gPool6p61_pool61_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0212 : BasePool := (.leaf ⟨((1805, -8018, 874), (-7790,
    -1501, 2318), (-2090, -1330, -7885)), 4, 6,
    0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0213 : BasePool := (.leaf ⟨((-2205, -3210, 7290), (6510,
    -5085, -270), (4590, 5670, 3885)), 0, 0, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0214 : BasePool := (.node gPool6p61_pool61_part_0212
    gPool6p61_pool61_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0215 : BasePool := (.leaf ⟨((-1731, -6930, -4158), (6930,
    915, -4410), (4158, -4410, 5619)), 0, 2,
    13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0216 : BasePool := (.leaf ⟨((2615, 7136, -3248), (-7840,
    2345, -1160), (-80, 3448, 7511)), 2, 6, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0217 : BasePool := (.node gPool6p61_pool61_part_0215
    gPool6p61_pool61_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0218 : BasePool := (.node gPool6p61_pool61_part_0214
    gPool6p61_pool61_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0219 : BasePool := (.node gPool6p61_pool61_part_0211
    gPool6p61_pool61_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0220 : BasePool := (.node gPool6p61_pool61_part_0204
    gPool6p61_pool61_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0221 : BasePool := (.leaf ⟨((-5149, -3382, 5510), (-2090,
    -5795, -5510),
    (6118, -4826, 2755)), 1, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0222 : BasePool := (.leaf ⟨((-6435, -2730, 4410), (-1386,
    7677, 2730), (-4998,
    1386, -6435)), 0, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0223 : BasePool := (.node gPool6p61_pool61_part_0221
    gPool6p61_pool61_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0224 : BasePool := (.leaf ⟨((1725, 2610, -7650), (2142,
    7395, 3006), (7794,
    -2610, 867)), 0, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0225 : BasePool := (.leaf ⟨((-6185, 5440, 680), (2720,
    3935,
    -6740), (-4760, -4820,
    -4735)), 2, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0226 : BasePool := (.node gPool6p61_pool61_part_0224
    gPool6p61_pool61_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0227 : BasePool := (.node gPool6p61_pool61_part_0223
    gPool6p61_pool61_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0228 : BasePool := (.leaf ⟨((-185, -1420, 8140), (-8260,
    -185, -220),
    (220, -8140, -1415)), 3, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0229 : BasePool := (.leaf ⟨((-6905, -3940, 2260), (140,
    -4295, -7060), (4540,
    -5860, 3655)), 3, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0230 : BasePool := (.node gPool6p61_pool61_part_0228
    gPool6p61_pool61_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0231 : BasePool := (.leaf ⟨((1415, 220, 8140), (-8140,
    -185,
    1420), (220,
    -8260, 185)), 4, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0232 : BasePool := (.leaf ⟨((-7347, 3654, 990), (3690,
    7395,
    90), (-846, 522,
    -8205)), 0, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0233 : BasePool := (.node gPool6p61_pool61_part_0231
    gPool6p61_pool61_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0234 : BasePool := (.node gPool6p61_pool61_part_0230
    gPool6p61_pool61_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0235 : BasePool := (.node gPool6p61_pool61_part_0227
    gPool6p61_pool61_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0236 : BasePool := (.leaf ⟨((-1347, -7290, 3654), (8154,
    -1245,
    522), (90, 3690, 7395)), 0, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0237 : BasePool := (.leaf ⟨((819, 4050, -7158), (-8130,
    1485, -90), (1242,
    7050, 4131)), 0, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0238 : BasePool := (.node gPool6p61_pool61_part_0236
    gPool6p61_pool61_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0239 : BasePool := (.leaf ⟨((-7395, 3654, 522), (3690,
    7347,
    846), (-90,
    990, -8205)), 0, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0240 : BasePool := (.leaf ⟨((-2115, -1758, -7794), (5310,
    5715, -2730), (5970,
    -5706, -333)), 0, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0241 : BasePool := (.node gPool6p61_pool61_part_0239
    gPool6p61_pool61_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0242 : BasePool := (.node gPool6p61_pool61_part_0238
    gPool6p61_pool61_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0243 : BasePool := (.leaf ⟨((41, 6488, 5120), (5800,
    3625,
    -4640),
    (-5888, 3616, -4535)), 1, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0244 : BasePool := (.leaf ⟨((4031, -7192, -580), (-7160,
    -3905, -1340),
    (892, 1156, -8135)), 1, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0245 : BasePool := (.node gPool6p61_pool61_part_0243
    gPool6p61_pool61_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0246 : BasePool := (.leaf ⟨((-6049, -5620, 368), (2668,
    -3335, -7076),
    (4960, -5060, 4255)), 1, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0247 : BasePool := (.leaf ⟨((1145, 4340, -6940), (5996,
    -5215, -2272), (-5572,
    -4720, -3871)), 1, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0248 : BasePool := (.node gPool6p61_pool61_part_0246
    gPool6p61_pool61_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0249 : BasePool := (.node gPool6p61_pool61_part_0245
    gPool6p61_pool61_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0250 : BasePool := (.node gPool6p61_pool61_part_0242
    gPool6p61_pool61_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0251 : BasePool := (.node gPool6p61_pool61_part_0235
    gPool6p61_pool61_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0252 : BasePool := (.node gPool6p61_pool61_part_0220
    gPool6p61_pool61_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0253 : BasePool := (.node gPool6p61_pool61_part_0189
    gPool6p61_pool61_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0254 : BasePool := (.node gPool6p61_pool61_part_0126
    gPool6p61_pool61_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0255 : BasePool := (.leaf ⟨((-8071, -1780, -28), (1172,
    -5215, -6304), (1340, -6160, 5345)), 1, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0256 : BasePool := (.leaf ⟨((-505, 5708, -5956), (4460,
    -4831, -5008), (-6940, -3520, -2785)), 1, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0257 : BasePool := (.node gPool6p61_pool61_part_0255
    gPool6p61_pool61_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0258 : BasePool := (.leaf ⟨((1985, -904, -7972), (-7160,
    -3905, -1340), (-3620, 7228, -1721)), 1, 5, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0259 : BasePool := (.leaf ⟨((385, -6380, -5240), (7660,
    2233, -2156), (3080, -4756, 6017)), 1, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0260 : BasePool := (.node gPool6p61_pool61_part_0258
    gPool6p61_pool61_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0261 : BasePool := (.node gPool6p61_pool61_part_0257
    gPool6p61_pool61_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0262 : BasePool := (.leaf ⟨((-1145, 8140, 860), (692,
    -769,
    8200), (8156, 1208, -575)), 2, 1, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0263 : BasePool := (.leaf ⟨((575, 5800, -5860), (-4232,
    5249, 4780), (7076, 2668, 3335)), 3, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0264 : BasePool := (.node gPool6p61_pool61_part_0262
    gPool6p61_pool61_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0265 : BasePool := (.leaf ⟨((-6649, -932, 4820), (4540,
    -4255, 5440), (1868, 7024, 3935)), 3, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0266 : BasePool := (.leaf ⟨((-2807, -3976, -6680),
    (-5176,
    -4343, 4760), (-5800, 5800, -1015)), 3, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0267 : BasePool := (.node gPool6p61_pool61_part_0265
    gPool6p61_pool61_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0268 : BasePool := (.node gPool6p61_pool61_part_0264
    gPool6p61_pool61_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0269 : BasePool := (.node gPool6p61_pool61_part_0261
    gPool6p61_pool61_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0270 : BasePool := (.leaf ⟨((-479, 428, -8240), (1420,
    8135,
    340), (8128, -1396, -545)), 3,
    1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0271 : BasePool := (.leaf ⟨((2681, -7340, -2692), (-6092,
    -3745, 4144), (-4900, 640, -6625)), 3, 2,
    11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0272 : BasePool := (.node gPool6p61_pool61_part_0270
    gPool6p61_pool61_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0273 : BasePool := (.leaf ⟨((-127, -680, -8236), (-3160,
    7615, -580), (7636, 3140, -377)), 3, 2,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0274 : BasePool := (.leaf ⟨((-2425, 5860, 5300), (6236,
    -1985, 5048), (4852, 5480, -3839)), 3, 2, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0275 : BasePool := (.node gPool6p61_pool61_part_0273
    gPool6p61_pool61_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0276 : BasePool := (.node gPool6p61_pool61_part_0272
    gPool6p61_pool61_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0277 : BasePool := (.leaf ⟨((3961, 6380, -3452), (-7052,
    2465, -3536), (-1700, 4640, 6625)),
    3, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0278 : BasePool := (.leaf ⟨((5921, -5300, -2272), (4628,
    2425, 6404), (-3440, -5860, 4705)), 3, 2,
    18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0279 : BasePool := (.node gPool6p61_pool61_part_0277
    gPool6p61_pool61_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0280 : BasePool := (.leaf ⟨((2135, 5080, -6160), (-7640,
    -553, -3104), (-2320, 6496, 4553)), 3,
    5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0281 : BasePool := (.leaf ⟨((-3335, -7540, 580), (5620,
    -2047, 5704), (-5060, 2696, 5953)), 3, 5, 4,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0282 : BasePool := (.node gPool6p61_pool61_part_0280
    gPool6p61_pool61_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0283 : BasePool := (.node gPool6p61_pool61_part_0279
    gPool6p61_pool61_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0284 : BasePool := (.node gPool6p61_pool61_part_0276
    gPool6p61_pool61_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0285 : BasePool := (.node gPool6p61_pool61_part_0269
    gPool6p61_pool61_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0286 : BasePool := (.leaf ⟨((-3655, -4292, 6044), (-4540,
    -4031, -5608),
    (5860, -5800, -575)), 3, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0287 : BasePool := (.leaf ⟨((-7615, 1432, 2876), (-2920,
    1,
    -7732), (-1340,
    -8140, 505)), 3, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0288 : BasePool := (.node gPool6p61_pool61_part_0286
    gPool6p61_pool61_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0289 : BasePool := (.leaf ⟨((-6335, 56, 5308), (4840,
    3455,
    5740), (-2180,
    7508, -2681)), 3, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0290 : BasePool := (.leaf ⟨((6215, -5060, 2020), (-4924,
    -3905, 5368), (-2332,
    -5240, -5951)), 4, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0291 : BasePool := (.node gPool6p61_pool61_part_0289
    gPool6p61_pool61_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0292 : BasePool := (.node gPool6p61_pool61_part_0288
    gPool6p61_pool61_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0293 : BasePool := (.leaf ⟨((6329, -5060, -1628), (-1628,
    -4255,
    6896), (-5060, -4960, -4255)), 4, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0294 : BasePool := (.leaf ⟨((5369, 6220, 892), (6092,
    -4865,
    -2744), (-1540, 2440, -7745)), 4, 2, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0295 : BasePool := (.node gPool6p61_pool61_part_0293
    gPool6p61_pool61_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0296 : BasePool := (.leaf ⟨((-6215, 2540, 4820), (-5260,
    -4703, -4304), (1420, -6304, 5153)), 4, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0297 : BasePool := (.leaf ⟨((-7265, 2300, 3200), (-1180,
    -7673, 2836), (3760, 2036, 7073)), 4, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0298 : BasePool := (.node gPool6p61_pool61_part_0296
    gPool6p61_pool61_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0299 : BasePool := (.node gPool6p61_pool61_part_0295
    gPool6p61_pool61_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0300 : BasePool := (.node gPool6p61_pool61_part_0292
    gPool6p61_pool61_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0301 : BasePool := (.leaf ⟨((6815,
    -4292, -1856), (-580, -4031, 7192), (-4640, -5800, -3625)), 4, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0302 : BasePool := (.leaf ⟨((2015, 5200,
    -6100), (-4400, 5975, 3640), (6700, 2360, 4225)), 3, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0303 : BasePool := (.node gPool6p61_pool61_part_0301
    gPool6p61_pool61_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0304 : BasePool := (.leaf ⟨((1375, 6860,
    -4400), (8140, -1375, 400), (-400, -4400, -6985)), 3, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0305 : BasePool := (.leaf ⟨((185, 4780, -6740),
    (5660, -4985, -3380), (-6020, -4540, -3385)), 4, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0306 : BasePool := (.node gPool6p61_pool61_part_0304
    gPool6p61_pool61_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0307 : BasePool := (.node gPool6p61_pool61_part_0303
    gPool6p61_pool61_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0308 : BasePool := (.leaf ⟨((189,
    3402, -7530), (7098, 3789, 1890), (4230, -6510, -2835)), 0, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0309 : BasePool := (.leaf ⟨((1485, 8070,
    -990), (-4950, 99, -6618), (-6450, 1782, 4851)), 0, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0310 : BasePool := (.node gPool6p61_pool61_part_0308
    gPool6p61_pool61_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0311 : BasePool := (.leaf ⟨((-2825,
    -7400, -2360), (-6952, 1289, 4280), (-3464, 3448, -6665)), 1, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0312 : BasePool := (.leaf ⟨((575,
    -7076, 4232), (5860, 3335, 4780), (-5800, 2668, 5249)), 3, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0313 : BasePool := (.node gPool6p61_pool61_part_0311
    gPool6p61_pool61_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0314 : BasePool := (.node gPool6p61_pool61_part_0310
    gPool6p61_pool61_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0315 : BasePool := (.node gPool6p61_pool61_part_0307
    gPool6p61_pool61_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0316 : BasePool := (.node gPool6p61_pool61_part_0300
    gPool6p61_pool61_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0317 : BasePool := (.node gPool6p61_pool61_part_0285
    gPool6p61_pool61_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0318 : BasePool := (.leaf ⟨((-6815, -4060, 2320), (2780,
    -6815, -3760), (3760, -2320, 6985)), 3, 0,
    1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0319 : BasePool := (.leaf ⟨((5575, -1700, -5860), (-3772,
    5279, -5120), (4796, 6128, 2785)), 2, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0320 : BasePool := (.node gPool6p61_pool61_part_0318
    gPool6p61_pool61_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0321 : BasePool := (.leaf ⟨((1805, 874, -8018), (-2090,
    -7885, -1330), (-7790, 2318, -1501)), 4, 5, 0,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0322 : BasePool := (.leaf ⟨((-4365, -6930, 1110), (5970,
    -2979, 4878), (-3690, 3378, 6579)), 0, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0323 : BasePool := (.node gPool6p61_pool61_part_0321
    gPool6p61_pool61_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0324 : BasePool := (.node gPool6p61_pool61_part_0320
    gPool6p61_pool61_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0325 : BasePool := (.leaf ⟨((2465, 7424, -2668), (7760,
    -2785, -580), (-1420, -2332, -7801)), 1, 5,
    1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0326 : BasePool := (.leaf ⟨((-1345, 1240, -8060), (7192,
    4031, -580), (3844, -7108, -1735)), 4, 1, 6,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0327 : BasePool := (.node gPool6p61_pool61_part_0325
    gPool6p61_pool61_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0328 : BasePool := (.leaf ⟨((-185, 6740, -4780), (-8140,
    673, 1264), (1420, 4736, 6623)), 4, 5, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0329 : BasePool := (.leaf ⟨((3591, 5700, 4788), (-3420,
    5985, -4560), (-6612, 0, 4959)), 0, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0330 : BasePool := (.node gPool6p61_pool61_part_0328
    gPool6p61_pool61_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0331 : BasePool := (.node gPool6p61_pool61_part_0327
    gPool6p61_pool61_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0332 : BasePool := (.node gPool6p61_pool61_part_0324
    gPool6p61_pool61_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0333 : BasePool := (.leaf ⟨((-7801, 580, 2668), (2668,
    3335,
    7076), (-580, 7540, -3335)), 4,
    3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0334 : BasePool := (.leaf ⟨((1015, 1160, 8120), (5800,
    -5887, 116), (5800, 5684, -1537)), 4, 6, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0335 : BasePool := (.node gPool6p61_pool61_part_0333
    gPool6p61_pool61_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0336 : BasePool := (.leaf ⟨((-6525, -4890, 1350), (-4350,
    6525, 2610), (-2610, 1350, -7725)), 0, 0,
    18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0337 : BasePool := (.leaf ⟨((-2233, -4060, -6844),
    (-6380,
    -3335, 4060), (-4756, 6380, -2233)), 1, 2,
    13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0338 : BasePool := (.node gPool6p61_pool61_part_0336
    gPool6p61_pool61_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0339 : BasePool := (.node gPool6p61_pool61_part_0335
    gPool6p61_pool61_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0340 : BasePool := (.leaf ⟨((-7315, -3230, 2090), (-3230,
    2717, -7106), (2090, -7106,
    -3667)), 3, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0341 : BasePool := (.leaf ⟨((-8189, -1102, 190), (190,
    -2755, -7790), (1102, -7714, 2755)),
    3, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0342 : BasePool := (.node gPool6p61_pool61_part_0340
    gPool6p61_pool61_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0343 : BasePool := (.leaf ⟨((6061, 4750, 3002), (-1102,
    -3325, 7486), (5510, -5890, -1805)),
    2, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0344 : BasePool := (.leaf ⟨((5715, 3510, 4830), (-5310,
    6045, 1890), (-2730, -4410, 6435)), 0, 0,
    6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0345 : BasePool := (.node gPool6p61_pool61_part_0343
    gPool6p61_pool61_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0346 : BasePool := (.node gPool6p61_pool61_part_0342
    gPool6p61_pool61_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0347 : BasePool := (.node gPool6p61_pool61_part_0339
    gPool6p61_pool61_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0348 : BasePool := (.node gPool6p61_pool61_part_0332
    gPool6p61_pool61_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0349 : BasePool := (.leaf ⟨((-7395, -3690, -90), (2610,
    -5085, -5970),
    (2610, -5370, 5715)), 0, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0350 : BasePool := (.leaf ⟨((8135, 860, 1180), (-1420,
    6215,
    5260), (-340,
    -5380, 6265)), 2, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0351 : BasePool := (.node gPool6p61_pool61_part_0349
    gPool6p61_pool61_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0352 : BasePool := (.leaf ⟨((3625, 640, 7400), (4640,
    -6625,
    -1700), (5800,
    4900, -3265)), 2, 0, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0353 : BasePool := (.leaf ⟨((5855, 5740, -1040), (-4460,
    3455, -6040), (-3760,
    4840, 5545)), 4, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0354 : BasePool := (.node gPool6p61_pool61_part_0352
    gPool6p61_pool61_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0355 : BasePool := (.node gPool6p61_pool61_part_0351
    gPool6p61_pool61_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0356 : BasePool := (.leaf ⟨((-5945, -4060, -4060), (-140,
    5945,
    -5740), (5740, -4060, -4345)), 4, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0357 : BasePool := (.leaf ⟨((-1865, -3760, -7120),
    (-7280,
    -2335,
    3140), (-3440, 6980, -2785)), 4, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0358 : BasePool := (.node gPool6p61_pool61_part_0356
    gPool6p61_pool61_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0359 : BasePool := (.leaf ⟨((-2465, 3860, -6880), (-6380,
    -5215, -640), (-4640, 5120, 4535)), 4, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0360 : BasePool := (.leaf ⟨((-8105, -1040, 1240), (1040,
    1505,
    8060), (-1240, 8060, -1345)), 1, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0361 : BasePool := (.node gPool6p61_pool61_part_0359
    gPool6p61_pool61_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0362 : BasePool := (.node gPool6p61_pool61_part_0358
    gPool6p61_pool61_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0363 : BasePool := (.node gPool6p61_pool61_part_0355
    gPool6p61_pool61_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0364 : BasePool := (.leaf ⟨((1495, 4960,
    6440), (-5440, -4255, 4540), (6040, -5060, 2495)), 2, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0365 : BasePool := (.leaf ⟨((7745, 1540,
    -2440), (-1660, 8095, -160), (2360, 640, 7895)), 3, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0366 : BasePool := (.node gPool6p61_pool61_part_0364
    gPool6p61_pool61_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0367 : BasePool := (.leaf ⟨((-2785, 580,
    -7760), (-4540, -6815, 1120), (-6320, 4640, 2615)), 4, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0368 : BasePool := (.leaf ⟨((-5975, -5200,
    2360), (4400, -2015, 6700), (-3640, 6100, 4225)), 4, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0369 : BasePool := (.node gPool6p61_pool61_part_0367
    gPool6p61_pool61_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0370 : BasePool := (.node gPool6p61_pool61_part_0366
    gPool6p61_pool61_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0371 : BasePool := (.leaf ⟨((-4365, -5970, -3690), (3006,
    -5517, 5370), (-6342, 1494, 5085)), 0, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0372 : BasePool := (.leaf ⟨((2541, 738, 7830), (7038,
    3459,
    -2610), (-3510, 7470, 435)), 0, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0373 : BasePool := (.node gPool6p61_pool61_part_0371
    gPool6p61_pool61_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0374 : BasePool := (.leaf ⟨((5085, 6510, -270), (6462,
    -4995, 1266), (834, -990, -8163)), 0, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0375 : BasePool := (.leaf ⟨((6525,
    1110, 4950), (-522, -7875, 2454), (5046, -2250, -6147)), 0, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0376 : BasePool := (.node gPool6p61_pool61_part_0374
    gPool6p61_pool61_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0377 : BasePool := (.node gPool6p61_pool61_part_0373
    gPool6p61_pool61_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0378 : BasePool := (.node gPool6p61_pool61_part_0370
    gPool6p61_pool61_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0379 : BasePool := (.node gPool6p61_pool61_part_0363
    gPool6p61_pool61_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0380 : BasePool := (.node gPool6p61_pool61_part_0348
    gPool6p61_pool61_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0381 : BasePool := (.node gPool6p61_pool61_part_0317
    gPool6p61_pool61_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0382 : BasePool := (.leaf ⟨((1245, 7290, 3690), (1782,
    -3885, 7074), (7974, -270,
    -2157)), 0, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0383 : BasePool := (.leaf ⟨((333, 5970, 5706), (7794,
    -2115,
    1758), (2730, 5310, -5715)),
    0, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0384 : BasePool := (.node gPool6p61_pool61_part_0382
    gPool6p61_pool61_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0385 : BasePool := (.leaf ⟨((2785, 7120, 3140), (-3440,
    -1865, 7280), (6980, -3760, 2335)),
    2, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0386 : BasePool := (.leaf ⟨((-3745, -640, -7340), (-7360,
    -55, 3760), (-340, 8240, -545)), 2, 0,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0387 : BasePool := (.node gPool6p61_pool61_part_0385
    gPool6p61_pool61_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0388 : BasePool := (.node gPool6p61_pool61_part_0384
    gPool6p61_pool61_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0389 : BasePool := (.leaf ⟨((6003, 5454, -1590), (4350,
    -2925, 6390), (3654, -5478,
    -4995)), 0, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0390 : BasePool := (.leaf ⟨((3123, 7314, 2250), (7650,
    -2925, -1110), (-186, 2502,
    -7875)), 0, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0391 : BasePool := (.node gPool6p61_pool61_part_0389
    gPool6p61_pool61_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0392 : BasePool := (.leaf ⟨((-6003, -4350, 3654), (-5454,
    2925, -5478), (1590,
    -6390, -4995)), 0, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0393 : BasePool := (.leaf ⟨((-2349, -3270, -7218), (7830,
    -2115, -1590), (-1218,
    -7290, 3699)), 0, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0394 : BasePool := (.node gPool6p61_pool61_part_0392
    gPool6p61_pool61_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0395 : BasePool := (.node gPool6p61_pool61_part_0391
    gPool6p61_pool61_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0396 : BasePool := (.node gPool6p61_pool61_part_0388
    gPool6p61_pool61_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0397 : BasePool := (.leaf ⟨((1827, 6990, 4014), (6786,
    -3555, 3102), (4350, 2610, -6525)), 0, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0398 : BasePool := (.leaf ⟨((-621, 1890, -8022), (4830,
    -6435,
    -1890), (-6678, -4830, -621)), 0, 3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0399 : BasePool := (.node gPool6p61_pool61_part_0397
    gPool6p61_pool61_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0400 : BasePool := (.leaf ⟨((-1245, -1422, -8046),
    (-5310,
    -6045, 1890), (-6210, 5454, -3)), 0, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0401 : BasePool := (.leaf ⟨((-8205, 666, 738), (90,
    -5613,
    6066),
    (990, 6030, 5565)), 0, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0402 : BasePool := (.node gPool6p61_pool61_part_0400
    gPool6p61_pool61_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0403 : BasePool := (.node gPool6p61_pool61_part_0399
    gPool6p61_pool61_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0404 : BasePool := (.leaf ⟨((-2205, -7578, -2454),
    (-3210,
    -1485, 7470), (-7290, 2946, -2547)), 0, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0405 : BasePool := (.leaf ⟨((7395, 2898, -2286), (-2610,
    7725, 1350), (2610, -486, 7827)), 0, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0406 : BasePool := (.node gPool6p61_pool61_part_0404
    gPool6p61_pool61_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0407 : BasePool := (.leaf ⟨((-2335, -6880, -3940),
    (7840, -2615, -80), (-1180, -3760, 7265)), 1, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0408 : BasePool := (.leaf ⟨((-2115, -3870, -6990),
    (3426, 6093, -4410), (7218, -4026, 45)), 0, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0409 : BasePool := (.node gPool6p61_pool61_part_0407
    gPool6p61_pool61_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0410 : BasePool := (.node gPool6p61_pool61_part_0406
    gPool6p61_pool61_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0411 : BasePool := (.node gPool6p61_pool61_part_0403
    gPool6p61_pool61_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0412 : BasePool := (.node gPool6p61_pool61_part_0396
    gPool6p61_pool61_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0413 : BasePool := (.leaf ⟨((-915, -8190, -630), (-2898,
    915, -7686), (7686, -630, -2973)), 0, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0414 : BasePool := (.leaf ⟨((6525,
    2610, -4350), (-2082, -5085, -6174), (-4626, 5970, -3357)), 0, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0415 : BasePool := (.node gPool6p61_pool61_part_0413
    gPool6p61_pool61_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0416 : BasePool := (.leaf ⟨((915, 630, 8190), (-7686,
    2973,
    630), (-2898, -7686, 915)), 0, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0417 : BasePool := (.leaf ⟨((-7395,
    -3690, 90), (-3654, 7347, 990), (-522, 846, -8205)), 0, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0418 : BasePool := (.node gPool6p61_pool61_part_0416
    gPool6p61_pool61_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0419 : BasePool := (.node gPool6p61_pool61_part_0415
    gPool6p61_pool61_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0420 : BasePool := (.leaf ⟨((-7101, 3618, -2190), (1218,
    -2349, -7830), (-4050, -7050, 1485)), 0, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0421 : BasePool := (.leaf ⟨((8211, 702, 630), (702, -861,
    -8190), (-630, 8190, -915)), 0, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0422 : BasePool := (.node gPool6p61_pool61_part_0420
    gPool6p61_pool61_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0423 : BasePool := (.leaf ⟨((6237, 4134, 3510), (3510,
    -7155, 2190), (4134, -162, -7155)), 0, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0424 : BasePool := (.leaf ⟨((6147,
    2454, -4950), (2250, -7875, -1110), (-5046, -522, -6525)), 0, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0425 : BasePool := (.node gPool6p61_pool61_part_0423
    gPool6p61_pool61_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0426 : BasePool := (.node gPool6p61_pool61_part_0422
    gPool6p61_pool61_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0427 : BasePool := (.node gPool6p61_pool61_part_0419
    gPool6p61_pool61_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0428 : BasePool := (.leaf ⟨((7389, -2502, 2730), (-3702,
    -5139, 5310), (90, -5970, -5715)), 0, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0429 : BasePool := (.leaf ⟨((-6861, -2502, 3870), (-3798,
    -861, -7290), (2610, -7830, -435)), 0, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0430 : BasePool := (.node gPool6p61_pool61_part_0428
    gPool6p61_pool61_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0431 : BasePool := (.leaf ⟨((6525, -4350, 2610), (4626,
    3357, -5970), (2082, 6174, 5085)), 0, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0432 : BasePool := (.leaf ⟨((-6045, -5382, 1674), (-4410,
    6045, 3510), (-3510, 1674, -7293)), 0, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0433 : BasePool := (.node gPool6p61_pool61_part_0431
    gPool6p61_pool61_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0434 : BasePool := (.node gPool6p61_pool61_part_0430
    gPool6p61_pool61_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0435 : BasePool := (.leaf ⟨((-7725, -2898, -486), (-2610,
    7395, -2610), (1350, -2286, -7827)), 0,
    6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0436 : BasePool := (.leaf ⟨((-5619, 5670, 2142), (-5670,
    -3885, -4590), (-2142, -4590, 6531)), 0, 3,
    4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0437 : BasePool := (.node gPool6p61_pool61_part_0435
    gPool6p61_pool61_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0438 : BasePool := (.leaf ⟨((-7725, 2250, 1890), (2934,
    5613, 5310), (162, 5634, -6045)), 0, 4,
    1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0439 : BasePool := (.leaf ⟨((-7587, 666, 3210), (-3270,
    -2115, -7290), (234, -7962, 2205)), 0, 4, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0440 : BasePool := (.node gPool6p61_pool61_part_0438
    gPool6p61_pool61_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0441 : BasePool := (.node gPool6p61_pool61_part_0437
    gPool6p61_pool61_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0442 : BasePool := (.node gPool6p61_pool61_part_0434
    gPool6p61_pool61_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0443 : BasePool := (.node gPool6p61_pool61_part_0427
    gPool6p61_pool61_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0444 : BasePool := (.node gPool6p61_pool61_part_0412
    gPool6p61_pool61_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0445 : BasePool := (.leaf ⟨((5161, 4648, 4480), (-6440,
    4105, 3160),
    (-448, -5464, 6185)), 1, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0446 : BasePool := (.leaf ⟨((7199, 1532, -3760), (860,
    6905,
    4460), (3968,
    -4276, 5855)), 1, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0447 : BasePool := (.node gPool6p61_pool61_part_0445
    gPool6p61_pool61_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0448 : BasePool := (.leaf ⟨((-6433, 2156, -4720), (844,
    -6983, -4340),
    (-5120, -3860, 5215)), 1, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0449 : BasePool := (.leaf ⟨((4417, 4456, 5380), (5656,
    -6017, 340), (4100,
    3500, -6265)), 1, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0450 : BasePool := (.node gPool6p61_pool61_part_0448
    gPool6p61_pool61_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0451 : BasePool := (.node gPool6p61_pool61_part_0447
    gPool6p61_pool61_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0452 : BasePool := (.leaf ⟨((4865, 3020, 5960), (6452,
    -4039, -3220),
    (1736, 6548, -4735)), 1, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0453 : BasePool := (.leaf ⟨((-4423, -5764, -3940), (164,
    4577, -6880), (6980,
    -3760, -2335)), 1, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0454 : BasePool := (.node gPool6p61_pool61_part_0452
    gPool6p61_pool61_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0455 : BasePool := (.leaf ⟨((-2135, -1880, -7760), (2728,
    -7721, 1120),
    (-7504, -2272, 2615)), 1, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0456 : BasePool := (.leaf ⟨((-647, 5404, 6220), (7004,
    3647,
    -2440),
    (-4340, 5080, -4865)), 1, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0457 : BasePool := (.node gPool6p61_pool61_part_0455
    gPool6p61_pool61_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0458 : BasePool := (.node gPool6p61_pool61_part_0454
    gPool6p61_pool61_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0459 : BasePool := (.node gPool6p61_pool61_part_0451
    gPool6p61_pool61_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0460 : BasePool := (.leaf ⟨((4417, 5380, 4456),
    (-4100, 6265, -3500), (-5656, -340, 6017)), 1, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0461 : BasePool := (.leaf ⟨((5161, 4480, 4648), (448,
    -6185, 5464), (6440, -3160, -4105)), 1, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0462 : BasePool := (.node gPool6p61_pool61_part_0460
    gPool6p61_pool61_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0463 : BasePool := (.leaf ⟨((-6433, -4720, 2156),
    (5120, -5215, 3860), (-844, 4340, 6983)), 1, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0464 : BasePool := (.leaf ⟨((4423, 3940, 5764), (-6980,
    2335, 3760), (164, -6880, 4577)), 1, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0465 : BasePool := (.node gPool6p61_pool61_part_0463
    gPool6p61_pool61_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0466 : BasePool := (.node gPool6p61_pool61_part_0462
    gPool6p61_pool61_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0467 : BasePool := (.leaf ⟨((2209, 6880, 4012),
    (7888, -2465, -116), (1100, 3860, -7225)), 1, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0468 : BasePool := (.leaf ⟨((7969, 2080, -692), (2192,
    -7585, 2444), (-20, -2540, -7865)), 1, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0469 : BasePool := (.node gPool6p61_pool61_part_0467
    gPool6p61_pool61_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0470 : BasePool := (.leaf ⟨((-5335, 5240, -3520),
    (-1144, -5335, -6208), (-6208, -3520, 4169)), 1, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0471 : BasePool := (.leaf ⟨((1543, 7900, 1876),
    (7780, -1985, 1960), (2324, 1400, -7807)), 1, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0472 : BasePool := (.node gPool6p61_pool61_part_0470
    gPool6p61_pool61_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0473 : BasePool := (.node gPool6p61_pool61_part_0469
    gPool6p61_pool61_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0474 : BasePool := (.node gPool6p61_pool61_part_0466
    gPool6p61_pool61_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0475 : BasePool := (.node gPool6p61_pool61_part_0459
    gPool6p61_pool61_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0476 : BasePool := (.leaf ⟨((-1961, -6320, -4952), (5552,
    2615, -5536), (5800, -4640, 3625)), 1, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0477 : BasePool := (.leaf ⟨((-7367, 1180, 3556), (-3140,
    2335, -7280), (-2044, -7840, -1633)), 1, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0478 : BasePool := (.node gPool6p61_pool61_part_0476
    gPool6p61_pool61_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0479 : BasePool := (.leaf ⟨((7337, -2320, -3016), (3760,
    3415, 6520), (-584, -7160, 4087)), 1, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0480 : BasePool := (.leaf ⟨((8159, 140, -1312), (-812,
    -5945, -5684), (-1040, 5740, -5855)), 1, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0481 : BasePool := (.node gPool6p61_pool61_part_0479
    gPool6p61_pool61_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0482 : BasePool := (.node gPool6p61_pool61_part_0478
    gPool6p61_pool61_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0483 : BasePool := (.leaf ⟨((-6017, 4756, -3080), (-2156,
    2233, 7660), (5240, 6380, -385)), 1, 4,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0484 : BasePool := (.leaf ⟨((-3881, -6392, 3520), (-7160,
    4105, -440), (-1408, -3256, -7465)), 1, 4, 4,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0485 : BasePool := (.node gPool6p61_pool61_part_0483
    gPool6p61_pool61_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0486 : BasePool := (.leaf ⟨((1543, 1876, 7900), (2324,
    -7807, 1400), (7780, 1960, -1985)), 1, 4, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0487 : BasePool := (.leaf ⟨((5249, 4568, 4460), (5800,
    -5825, -860), (2668, 3676, -6905)), 1, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0488 : BasePool := (.node gPool6p61_pool61_part_0486
    gPool6p61_pool61_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0489 : BasePool := (.node gPool6p61_pool61_part_0485
    gPool6p61_pool61_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0490 : BasePool := (.node gPool6p61_pool61_part_0482
    gPool6p61_pool61_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0491 : BasePool := (.leaf ⟨((7969, -692, 2080), (-20,
    -7865,
    -2540), (2192, 2444, -7585)),
    1, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0492 : BasePool := (.leaf ⟨((4729, 5428, 4060), (6580,
    -4865, -1160), (1628, 3896, -7105)), 1, 4,
    9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0493 : BasePool := (.node gPool6p61_pool61_part_0491
    gPool6p61_pool61_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0494 : BasePool := (.leaf ⟨((8159, -1312, 140), (-1040,
    -5855, 5740), (-812, -5684, -5945)), 1, 4,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0495 : BasePool := (.leaf ⟨((-7337, 3016, 2320), (-584,
    4087, -7160), (-3760, -6520, -3415)), 1, 4, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0496 : BasePool := (.node gPool6p61_pool61_part_0494
    gPool6p61_pool61_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0497 : BasePool := (.node gPool6p61_pool61_part_0493
    gPool6p61_pool61_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0498 : BasePool := (.leaf ⟨((7367, -3556, -1180), (2044,
    1633, 7840), (-3140, -7280, 2335)),
    1, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0499 : BasePool := (.leaf ⟨((-7511, 3448, -80), (-1160,
    -2345, 7840), (3248, 7136, 2615)), 1, 4,
    18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0500 : BasePool := (.node gPool6p61_pool61_part_0498
    gPool6p61_pool61_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0501 : BasePool := (.leaf ⟨((-3935, -7232, 724), (7120,
    -4001, -1268), (1460, 20, 8135)), 1, 5,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0502 : BasePool := (.leaf ⟨((-1015, -8200, 200), (-8120,
    1033, 1144), (-1160, -56, -8183)), 1, 5, 7,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0503 : BasePool := (.node gPool6p61_pool61_part_0501
    gPool6p61_pool61_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0504 : BasePool := (.node gPool6p61_pool61_part_0500
    gPool6p61_pool61_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0505 : BasePool := (.node gPool6p61_pool61_part_0497
    gPool6p61_pool61_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0506 : BasePool := (.node gPool6p61_pool61_part_0490
    gPool6p61_pool61_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0507 : BasePool := (.node gPool6p61_pool61_part_0475
    gPool6p61_pool61_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0508 : BasePool := (.node gPool6p61_pool61_part_0444
    gPool6p61_pool61_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0509 : BasePool := (.node gPool6p61_pool61_part_0381
    gPool6p61_pool61_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61_part_0510 : BasePool := (.node gPool6p61_pool61_part_0254
    gPool6p61_pool61_part_0509)

/-- Generated certificate root. -/
noncomputable def pool61 : BasePool := gPool6p61_pool61_part_0510

theorem pool61_ok : poolValid 19 29 dirs19 dirs29 pool61 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
