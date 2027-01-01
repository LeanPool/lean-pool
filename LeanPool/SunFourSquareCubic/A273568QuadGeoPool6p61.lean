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
noncomputable abbrev gPool6p61_pool61Part0000 : BasePool := (.leaf ⟨((4423, 1420, 6836), (6380,
    2465, -4640), (-2836, 7760, 223)), 2, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0001 : BasePool := (.leaf ⟨((-5953, 5060, -2696), (580,
    -3335,
    -7540), (-5704, -5620, 2047)), 2, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0002 : BasePool := (.node gPool6p61_pool61Part0000
    gPool6p61_pool61Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0003 : BasePool := (.leaf ⟨((-4225, 6700, 2360), (748,
    -2311, 7900), (7064, 4252, 575)), 3, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0004 : BasePool := (.leaf ⟨((2689, 6152, -4820), (-6280,
    4735,
    2540), (4652, 2836, 6215)), 3, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0005 : BasePool := (.node gPool6p61_pool61Part0003
    gPool6p61_pool61Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0006 : BasePool := (.node gPool6p61_pool61Part0002
    gPool6p61_pool61Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0007 : BasePool := (.leaf ⟨((545, -8240, -340), (3616,
    545, -7412), (7412, 340, 3641)), 3, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0008 : BasePool := (.leaf ⟨((-7807, -1400, 2324), (1960,
    1985,
    7780), (-1876, 7900, -1543)), 3, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0009 : BasePool := (.node gPool6p61_pool61Part0007
    gPool6p61_pool61Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0010 : BasePool := (.leaf ⟨((-4423, 3940, -5764), (6980,
    2335, -3760), (-164, -6880, -4577)), 3, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0011 : BasePool := (.leaf ⟨((-6535, 1660, -4780), (1436,
    8095,
    848), (4852, -160, -6689)), 3, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0012 : BasePool := (.node gPool6p61_pool61Part0010
    gPool6p61_pool61Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0013 : BasePool := (.node gPool6p61_pool61Part0009
    gPool6p61_pool61Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0014 : BasePool := (.node gPool6p61_pool61Part0006
    gPool6p61_pool61Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0015 : BasePool := (.leaf ⟨((-7735, -1040,
    2720), (16, -7735, -2912), (2912, -2720, 7241)), 3, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0016 : BasePool := (.leaf ⟨((-3199, -6680, 3668),
    (4568, -4865, -4876), (6100, 140, 5575)), 3, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0017 : BasePool := (.node gPool6p61_pool61Part0015
    gPool6p61_pool61Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0018 : BasePool := (.leaf ⟨((6497, -1760, 4796),
    (-4400, 2015, 6700), (-2596, -7820, 647)), 3, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0019 : BasePool := (.leaf ⟨((5407, 6224, 580), (-2176,
    2593, -7540), (-5860, 4780, 3335)), 3, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0020 : BasePool := (.node gPool6p61_pool61Part0018
    gPool6p61_pool61Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0021 : BasePool := (.node gPool6p61_pool61Part0017
    gPool6p61_pool61Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0022 : BasePool := (.leaf ⟨((4423, 6836, 1420),
    (2836, -223, -7760), (-6380, 4640, -2465)), 3, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0023 : BasePool := (.leaf ⟨((2465, -6380, -4640),
    (3188, -3641, 6700), (-7216, -3788, 1375)), 4, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0024 : BasePool := (.node gPool6p61_pool61Part0022
    gPool6p61_pool61Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0025 : BasePool := (.leaf ⟨((1705, -3760,
    7160), (7888, -841, -2320), (1784, 7312, 3415)), 4, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0026 : BasePool := (.leaf ⟨((4703, 6304, -2540),
    (4304, -5153, -4820), (-5260, 1420, -6215)), 4, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0027 : BasePool := (.node gPool6p61_pool61Part0025
    gPool6p61_pool61Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0028 : BasePool := (.node gPool6p61_pool61Part0024
    gPool6p61_pool61Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0029 : BasePool := (.node gPool6p61_pool61Part0021
    gPool6p61_pool61Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0030 : BasePool := (.node gPool6p61_pool61Part0014
    gPool6p61_pool61Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0031 : BasePool := (.leaf ⟨((-4703, 2540, -6304), (5260,
    6215, -1420), (4304, -4820, -5153)), 4, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0032 : BasePool := (.leaf ⟨((-5215, 6160, 1780), (6304,
    5345, -28), (-1172, 1340, -8071)), 4, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0033 : BasePool := (.node gPool6p61_pool61Part0031
    gPool6p61_pool61Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0034 : BasePool := (.leaf ⟨((2785, -160, -7780), (1616,
    8095, 412), (7612, -1660, 2759)), 4, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0035 : BasePool := (.leaf ⟨((-3641, -6700, 3188), (-3788,
    -1375, -7216), (6380, -4640, -2465)), 4, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0036 : BasePool := (.node gPool6p61_pool61Part0034
    gPool6p61_pool61Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0037 : BasePool := (.node gPool6p61_pool61Part0033
    gPool6p61_pool61Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0038 : BasePool := (.leaf ⟨((-3647, -5080, -5404), (2440,
    4865, -6220), (7004, -4340, -647)), 4, 3, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0039 : BasePool := (.leaf ⟨((2425, -5860, 5300), (-6236,
    1985, 5048), (-4852, -5480, -3839)), 4, 3, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0040 : BasePool := (.node gPool6p61_pool61Part0038
    gPool6p61_pool61Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0041 : BasePool := (.leaf ⟨((-3641, 3188, -6700), (-6380,
    2465, 4640), (3788, 7216, 1375)), 4, 4, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0042 : BasePool := (.leaf ⟨((6569, 5008, 280), (-4400,
    5975,
    -3640), (-2408, 2744, 7415)), 4, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0043 : BasePool := (.node gPool6p61_pool61Part0041
    gPool6p61_pool61Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0044 : BasePool := (.node gPool6p61_pool61Part0040
    gPool6p61_pool61Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0045 : BasePool := (.node gPool6p61_pool61Part0037
    gPool6p61_pool61Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0046 : BasePool := (.leaf ⟨((2495, 6040, -5060), (232,
    5249,
    6380), (7876, -2068, 1415)), 4,
    4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0047 : BasePool := (.leaf ⟨((-5047, 6496, -800), (6304,
    4553, -2800), (-1760, -2320, -7735)), 4, 4, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0048 : BasePool := (.node gPool6p61_pool61Part0046
    gPool6p61_pool61Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0049 : BasePool := (.leaf ⟨((-2425, -5300, 5860), (4852,
    3839, 5480), (-6236, 5048, 1985)), 4, 4, 19,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0050 : BasePool := (.leaf ⟨((1015, -1160, 8120), (-5080,
    6335, 1540), (-6440, -5180, 65)), 2, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0051 : BasePool := (.node gPool6p61_pool61Part0049
    gPool6p61_pool61Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0052 : BasePool := (.node gPool6p61_pool61Part0048
    gPool6p61_pool61Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0053 : BasePool := (.leaf ⟨((-435, -7830, -2610), (-1674,
    2643, -7650), (8082, 126, -1725)), 0, 1,
    8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0054 : BasePool := (.leaf ⟨((-3069, -7470, 1758), (6450,
    -1485, 4950), (-4158, 3210, 6381)), 0, 2, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0055 : BasePool := (.node gPool6p61_pool61Part0053
    gPool6p61_pool61Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0056 : BasePool := (.leaf ⟨((-1079, 8128, -1040), (-5440,
    -1495, -6040), (-6128, -104, 5545)), 1, 1,
    8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0057 : BasePool := (.leaf ⟨((6401, -5032, -1420), (1000,
    -1025, 8140), (-5132, -6476, -185)), 1, 1, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0058 : BasePool := (.node gPool6p61_pool61Part0056
    gPool6p61_pool61Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0059 : BasePool := (.node gPool6p61_pool61Part0055
    gPool6p61_pool61Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0060 : BasePool := (.node gPool6p61_pool61Part0052
    gPool6p61_pool61Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0061 : BasePool := (.node gPool6p61_pool61Part0045
    gPool6p61_pool61Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0062 : BasePool := (.node gPool6p61_pool61Part0030
    gPool6p61_pool61Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0063 : BasePool := (.leaf ⟨((-1079, -1040, 8128), (6128,
    -5545,
    104), (5440, 6040, 1495)), 1, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0064 : BasePool := (.leaf ⟨((-6559, -640, 4988), (4688,
    -3745, 5684),
    (1820, 7340, 3335)), 1, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0065 : BasePool := (.node gPool6p61_pool61Part0063
    gPool6p61_pool61Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0066 : BasePool := (.leaf ⟨((-319, 4060, -7192), (-6692,
    -4345,
    -2156), (-4840, 5740, 3455)), 3, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0067 : BasePool := (.leaf ⟨((4541, 6650, 1862), (1862,
    -3325, 7334),
    (6650, -3610, -3325)), 1, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0068 : BasePool := (.node gPool6p61_pool61Part0066
    gPool6p61_pool61Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0069 : BasePool := (.node gPool6p61_pool61Part0065
    gPool6p61_pool61Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0070 : BasePool := (.leaf ⟨((7315, -3230, -2090), (1102,
    6061, -5510), (3686, 4598, 5795)), 1, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0071 : BasePool := (.leaf ⟨((7315, -2090, -3230), (-3686,
    -5795,
    -4598), (-1102, 5510, -6061)), 1, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0072 : BasePool := (.node gPool6p61_pool61Part0070
    gPool6p61_pool61Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0073 : BasePool := (.leaf ⟨((-7875, 1110, -2250), (2502,
    2925, -7314), (-186, -7650, -3123)), 0, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0074 : BasePool := (.leaf ⟨((-6093, 4026, 3870), (4410,
    -45,
    6990), (3426, 7218, -2115)), 0, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0075 : BasePool := (.node gPool6p61_pool61Part0073
    gPool6p61_pool61Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0076 : BasePool := (.node gPool6p61_pool61Part0072
    gPool6p61_pool61Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0077 : BasePool := (.node gPool6p61_pool61Part0069
    gPool6p61_pool61Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0078 : BasePool := (.leaf ⟨((-4995, -4890,
    -4410), (4698, -6525, 1914), (-4614, -1350, 6723)), 0, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0079 : BasePool := (.leaf ⟨((6237, 4830, 2466),
    (5166, -6435, -462), (1650, 1890, -7875)), 0, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0080 : BasePool := (.node gPool6p61_pool61Part0078
    gPool6p61_pool61Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0081 : BasePool := (.leaf ⟨((-2979, -6930,
    -3378), (5970, -4365, 3690), (-4878, -1110, 6579)), 0, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0082 : BasePool := (.leaf ⟨((-5945, 4060,
    4060), (-4676, -6815, -32), (3332, -2320, 7199)), 1, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0083 : BasePool := (.node gPool6p61_pool61Part0081
    gPool6p61_pool61Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0084 : BasePool := (.node gPool6p61_pool61Part0080
    gPool6p61_pool61Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0085 : BasePool := (.leaf ⟨((5767, 5860, 844), (-3100,
    1985,
    7400), (5044, -5480, 3583)), 1, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0086 : BasePool := (.leaf ⟨((2425,
    7900, -140), (-1508, 319, -8120), (-7756, 2408, 1535)), 1, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0087 : BasePool := (.node gPool6p61_pool61Part0085
    gPool6p61_pool61Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0088 : BasePool := (.leaf ⟨((3679,
    4672, -5740), (2320, -6815, -4060), (-7028, 196, -4345)), 2, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0089 : BasePool := (.leaf ⟨((6601, 1568,
    -4720), (4960, -1495, 6440), (368, -7976, -2135)), 4, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0090 : BasePool := (.node gPool6p61_pool61Part0088
    gPool6p61_pool61Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0091 : BasePool := (.node gPool6p61_pool61Part0087
    gPool6p61_pool61Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0092 : BasePool := (.node gPool6p61_pool61Part0084
    gPool6p61_pool61Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0093 : BasePool := (.node gPool6p61_pool61Part0077
    gPool6p61_pool61Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0094 : BasePool := (.leaf ⟨((7361, 3748, 280), (220, 185,
    -8260), (-3752, 7364, 65)), 4, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0095 : BasePool := (.leaf ⟨((-2335, -7280, -3140),
    (-3328,
    3871, -6500), (7196, -572, -4025)), 4, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0096 : BasePool := (.node gPool6p61_pool61Part0094
    gPool6p61_pool61Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0097 : BasePool := (.leaf ⟨((-5825, -5860, 200), (-5156,
    4985, -4108), (2792, -3020, -7169)), 4, 2, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0098 : BasePool := (.leaf ⟨((-6601, 4720, -1568), (-368,
    2135, 7976), (4960, 6440, -1495)), 4, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0099 : BasePool := (.node gPool6p61_pool61Part0097
    gPool6p61_pool61Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0100 : BasePool := (.node gPool6p61_pool61Part0096
    gPool6p61_pool61Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0101 : BasePool := (.leaf ⟨((-7127, -640, 4136), (3520,
    -5335, 5240), (2264, 6280, 4873)), 4, 3,
    11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0102 : BasePool := (.leaf ⟨((-5729, -5440, -2428),
    (-1072,
    4255, -7004), (5860, -4540, -3655)), 4, 3, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0103 : BasePool := (.node gPool6p61_pool61Part0101
    gPool6p61_pool61Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0104 : BasePool := (.leaf ⟨((-2135, -2320, 7640), (3152,
    -7511, -1400), (7336, 2552, 2825)), 4, 4,
    10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0105 : BasePool := (.leaf ⟨((-3487, -6884, -2960), (5884,
    -4537, 3620), (-4640, -580, 6815)), 4, 4, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0106 : BasePool := (.node gPool6p61_pool61Part0104
    gPool6p61_pool61Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0107 : BasePool := (.node gPool6p61_pool61Part0103
    gPool6p61_pool61Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0108 : BasePool := (.node gPool6p61_pool61Part0100
    gPool6p61_pool61Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0109 : BasePool := (.leaf ⟨((5729, 2428, 5440), (-5860,
    3655, 4540), (-1072, -7004,
    4255)), 4, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0110 : BasePool := (.leaf ⟨((1015, 8120, -1160), (-7192,
    319, -4060), (-3944, 1508,
    7105)), 3, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0111 : BasePool := (.node gPool6p61_pool61Part0109
    gPool6p61_pool61Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0112 : BasePool := (.leaf ⟨((-2755, 5510, 5510), (-6118,
    -5149, 2090), (4826,
    -3382, 5795)), 1, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0113 : BasePool := (.leaf ⟨((-4345, -6860, 1540), (1540,
    -2695, -7660), (6860,
    -3740, 2695)), 4, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0114 : BasePool := (.node gPool6p61_pool61Part0112
    gPool6p61_pool61Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0115 : BasePool := (.node gPool6p61_pool61Part0111
    gPool6p61_pool61Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0116 : BasePool := (.leaf ⟨((-6381, 3210, -4158), (-4950,
    -1485,
    6450), (1758, 7470, 3069)), 0, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0117 : BasePool := (.leaf ⟨((5715, -2610, 5370), (-4722,
    -6525, 1854),
    (3654, -4350, -6003)), 0, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0118 : BasePool := (.node gPool6p61_pool61Part0116
    gPool6p61_pool61Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0119 : BasePool := (.leaf ⟨((-6905, -4340, -1340), (3052,
    -6239,
    4480), (-3364, 3248, 6815)), 1, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0120 : BasePool := (.leaf ⟨((3745, 7360, -340), (-6256,
    2975, -4508),
    (-3892, 2300, 6919)), 2, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0121 : BasePool := (.node gPool6p61_pool61Part0119
    gPool6p61_pool61Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0122 : BasePool := (.node gPool6p61_pool61Part0118
    gPool6p61_pool61Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0123 : BasePool := (.node gPool6p61_pool61Part0115
    gPool6p61_pool61Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0124 : BasePool := (.node gPool6p61_pool61Part0108
    gPool6p61_pool61Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0125 : BasePool := (.node gPool6p61_pool61Part0093
    gPool6p61_pool61Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0126 : BasePool := (.node gPool6p61_pool61Part0062
    gPool6p61_pool61Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0127 : BasePool := (.leaf ⟨((2041, 580, 7988), (4388,
    6815,
    -1616), (-6700, 4640, 1375)), 2, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0128 : BasePool := (.leaf ⟨((-1543,
    7780, -2324), (7900, 1985, 1400), (1876, -1960, -7807)), 4, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0129 : BasePool := (.node gPool6p61_pool61Part0127
    gPool6p61_pool61Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0130 : BasePool := (.leaf ⟨((-3357, -4626, 5970), (4350,
    -6525, -2610), (6174, 2082, 5085)), 0, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0131 : BasePool := (.leaf ⟨((1805, -5510, 5890), (3002,
    6061, 4750), (-7486, 1102, 3325)), 4, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0132 : BasePool := (.node gPool6p61_pool61Part0130
    gPool6p61_pool61Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0133 : BasePool := (.node gPool6p61_pool61Part0129
    gPool6p61_pool61Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0134 : BasePool := (.leaf ⟨((-5715, -5370, 2610), (-3654,
    6003, 4350), (-4722, 1854, -6525)), 0, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0135 : BasePool := (.leaf ⟨((-6905, -1340, -4340), (3364,
    -6815, -3248), (-3052, -4480, 6239)), 1, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0136 : BasePool := (.node gPool6p61_pool61Part0134
    gPool6p61_pool61Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0137 : BasePool := (.leaf ⟨((3745, -340, 7360), (-3892,
    6919, 2300), (-6256, -4508, 2975)), 3, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0138 : BasePool := (.leaf ⟨((-1735, -3380, 7340), (-4372,
    -5921, -3760), (6796, -4672, -545)), 3, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0139 : BasePool := (.node gPool6p61_pool61Part0137
    gPool6p61_pool61Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0140 : BasePool := (.node gPool6p61_pool61Part0136
    gPool6p61_pool61Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0141 : BasePool := (.node gPool6p61_pool61Part0133
    gPool6p61_pool61Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0142 : BasePool := (.leaf ⟨((-1961, 5552, 5800), (-6320,
    2615, -4640), (-4952, -5536,
    3625)), 3, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0143 : BasePool := (.leaf ⟨((1543, 2324, -7780), (1876,
    -7807, -1960), (-7900, -1400,
    -1985)), 4, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0144 : BasePool := (.node gPool6p61_pool61Part0142
    gPool6p61_pool61Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0145 : BasePool := (.leaf ⟨((-6535, 5060, 20), (4820,
    6215,
    2540), (1540, 2020,
    -7865)), 1, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0146 : BasePool := (.leaf ⟨((1725, -7650, 2610), (7794,
    867,
    -2610), (2142, 3006, 7395)),
    0, 1, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0147 : BasePool := (.node gPool6p61_pool61Part0145
    gPool6p61_pool61Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0148 : BasePool := (.node gPool6p61_pool61Part0144
    gPool6p61_pool61Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0149 : BasePool := (.leaf ⟨((6435, -4410, 2730), (4998,
    6435, -1386), (-1386, 2730,
    7677)), 0, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0150 : BasePool := (.leaf ⟨((2115, 1590, 7830), (-7290,
    3699, 1218), (-3270, -7218, 2349)),
    0, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0151 : BasePool := (.node gPool6p61_pool61Part0149
    gPool6p61_pool61Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0152 : BasePool := (.leaf ⟨((7175, -2140, 3500), (-140,
    -7175, -4100), (4100, 3500, -6265)),
    1, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0153 : BasePool := (.leaf ⟨((-575, 7900, -2360), (3100,
    -1985, -7400), (-7640, -1400, -2825)), 1, 0,
    12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0154 : BasePool := (.node gPool6p61_pool61Part0152
    gPool6p61_pool61Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0155 : BasePool := (.node gPool6p61_pool61Part0151
    gPool6p61_pool61Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0156 : BasePool := (.node gPool6p61_pool61Part0148
    gPool6p61_pool61Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0157 : BasePool := (.node gPool6p61_pool61Part0141
    gPool6p61_pool61Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0158 : BasePool := (.leaf ⟨((-6905, 2260, -3940), (4540,
    3655, -5860),
    (140, -7060, -4295)), 2, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0159 : BasePool := (.leaf ⟨((-1485, 4806, -6558), (8070,
    1683, -594), (990,
    -6510, -4995)), 0, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0160 : BasePool := (.node gPool6p61_pool61Part0158
    gPool6p61_pool61Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0161 : BasePool := (.leaf ⟨((-2115, -7794, -1758),
    (-5970,
    333, 5706),
    (-5310, 2730, -5715)), 0, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0162 : BasePool := (.leaf ⟨((-2759, 6388, -4460), (-7340,
    -545, 3760),
    (2612, 5216, 5855)), 1, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0163 : BasePool := (.node gPool6p61_pool61Part0161
    gPool6p61_pool61Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0164 : BasePool := (.node gPool6p61_pool61Part0160
    gPool6p61_pool61Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0165 : BasePool := (.leaf ⟨((1207, 8176, -80), (2576,
    -457,
    -7840), (-7760, 1120, -2615)), 1, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0166 : BasePool := (.leaf ⟨((8071, 28, 1780), (-1340,
    -5345,
    6160),
    (1172, -6304, -5215)), 1, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0167 : BasePool := (.node gPool6p61_pool61Part0165
    gPool6p61_pool61Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0168 : BasePool := (.leaf ⟨((-4031, 580, 7192), (892,
    -8135,
    1156),
    (7160, 1340, 3905)), 1, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0169 : BasePool := (.leaf ⟨((385, -5240, -6380), (3080,
    6017, -4756), (7660,
    -2156, 2233)), 1, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0170 : BasePool := (.node gPool6p61_pool61Part0168
    gPool6p61_pool61Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0171 : BasePool := (.node gPool6p61_pool61Part0167
    gPool6p61_pool61Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0172 : BasePool := (.node gPool6p61_pool61Part0164
    gPool6p61_pool61Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0173 : BasePool := (.leaf ⟨((3961, -3452, 6380), (1700,
    -6625, -4640), (7052, 3536, -2465)), 2, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0174 : BasePool := (.leaf ⟨((5921, -2272, -5300), (3440,
    -4705, 5860), (-4628, -6404, -2425)), 2, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0175 : BasePool := (.node gPool6p61_pool61Part0173
    gPool6p61_pool61Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0176 : BasePool := (.leaf ⟨((2425, -5300, -5860),
    (-4852, 3839, -5480), (6236, 5048, -1985)), 2, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0177 : BasePool := (.leaf ⟨((-6815, 580, 4640), (1828,
    7879, 1700), (-4304, 2428, -6625)), 2, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0178 : BasePool := (.node gPool6p61_pool61Part0176
    gPool6p61_pool61Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0179 : BasePool := (.node gPool6p61_pool61Part0175
    gPool6p61_pool61Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0180 : BasePool := (.leaf ⟨((2807, 6680,
    3976), (-5800, -1015, 5800), (5176, -4760, 4343)), 2, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0181 : BasePool := (.leaf ⟨((575, -5860, 5800),
    (7076, 3335, 2668), (-4232, 4780, 5249)), 2, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0182 : BasePool := (.node gPool6p61_pool61Part0180
    gPool6p61_pool61Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0183 : BasePool := (.leaf ⟨((385, 7060, 4280),
    (-364, 4295, -7052), (-8248, 140, 511)), 2, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0184 : BasePool := (.leaf ⟨((-7337, 2320, -3016), (-400,
    -6985, -4400), (-3784, -3760, 6313)), 2, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0185 : BasePool := (.node gPool6p61_pool61Part0183
    gPool6p61_pool61Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0186 : BasePool := (.node gPool6p61_pool61Part0182
    gPool6p61_pool61Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0187 : BasePool := (.node gPool6p61_pool61Part0179
    gPool6p61_pool61Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0188 : BasePool := (.node gPool6p61_pool61Part0172
    gPool6p61_pool61Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0189 : BasePool := (.node gPool6p61_pool61Part0157
    gPool6p61_pool61Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0190 : BasePool := (.leaf ⟨((-4985, 4780, -4540), (6100,
    5503, -904), (2500, -3896, -6847)), 2, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0191 : BasePool := (.leaf ⟨((1145, -860, -8140), (-8156,
    575, -1208), (692, 8200, -769)), 3, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0192 : BasePool := (.node gPool6p61_pool61Part0190
    gPool6p61_pool61Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0193 : BasePool := (.leaf ⟨((6215, 2020, -5060), (-2332,
    -5951, -5240), (-4924, 5368, -3905)), 4, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0194 : BasePool := (.leaf ⟨((6329, -1628, -5060), (-5060,
    -4255, -4960), (-1628, 6896, -4255)), 4, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0195 : BasePool := (.node gPool6p61_pool61Part0193
    gPool6p61_pool61Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0196 : BasePool := (.node gPool6p61_pool61Part0192
    gPool6p61_pool61Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0197 : BasePool := (.leaf ⟨((6089, 5200, -2048), (-5552,
    5975, -1336), (640, 2360, 7895)), 4, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0198 : BasePool := (.leaf ⟨((-599, 8240, -232), (-3632,
    -55,
    7424), (7400, 640, 3625)), 4, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0199 : BasePool := (.node gPool6p61_pool61Part0197
    gPool6p61_pool61Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0200 : BasePool := (.leaf ⟨((7265, -3200, -2300), (-3760,
    -7073, -2036), (-1180, 2836, -7673)), 4, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0201 : BasePool := (.leaf ⟨((435, 6786, -4698), (-7830,
    1827, 1914), (2610, 4350, 6525)), 0, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0202 : BasePool := (.node gPool6p61_pool61Part0200
    gPool6p61_pool61Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0203 : BasePool := (.node gPool6p61_pool61Part0199
    gPool6p61_pool61Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0204 : BasePool := (.node gPool6p61_pool61Part0196
    gPool6p61_pool61Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0205 : BasePool := (.leaf ⟨((-2015, 6100, -5200), (6700,
    4225, 2360), (4400, -3640, -5975)), 2, 0,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0206 : BasePool := (.leaf ⟨((1485, -990, 8070), (6450,
    -4851, -1782), (4950, 6618, -99)), 0, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0207 : BasePool := (.node gPool6p61_pool61Part0205
    gPool6p61_pool61Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0208 : BasePool := (.leaf ⟨((5575, -2156, 5708), (-140,
    -7775, -2800), (6100, 1792, -5281)), 2, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0209 : BasePool := (.leaf ⟨((1705, -6160, 5240), (-7984,
    -2135, 88), (1288, -5080, -6391)), 4, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0210 : BasePool := (.node gPool6p61_pool61Part0208
    gPool6p61_pool61Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0211 : BasePool := (.node gPool6p61_pool61Part0207
    gPool6p61_pool61Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0212 : BasePool := (.leaf ⟨((1805, -8018, 874), (-7790,
    -1501, 2318), (-2090, -1330, -7885)), 4, 6,
    0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0213 : BasePool := (.leaf ⟨((-2205, -3210, 7290), (6510,
    -5085, -270), (4590, 5670, 3885)), 0, 0, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0214 : BasePool := (.node gPool6p61_pool61Part0212
    gPool6p61_pool61Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0215 : BasePool := (.leaf ⟨((-1731, -6930, -4158), (6930,
    915, -4410), (4158, -4410, 5619)), 0, 2,
    13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0216 : BasePool := (.leaf ⟨((2615, 7136, -3248), (-7840,
    2345, -1160), (-80, 3448, 7511)), 2, 6, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0217 : BasePool := (.node gPool6p61_pool61Part0215
    gPool6p61_pool61Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0218 : BasePool := (.node gPool6p61_pool61Part0214
    gPool6p61_pool61Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0219 : BasePool := (.node gPool6p61_pool61Part0211
    gPool6p61_pool61Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0220 : BasePool := (.node gPool6p61_pool61Part0204
    gPool6p61_pool61Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0221 : BasePool := (.leaf ⟨((-5149, -3382, 5510), (-2090,
    -5795, -5510),
    (6118, -4826, 2755)), 1, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0222 : BasePool := (.leaf ⟨((-6435, -2730, 4410), (-1386,
    7677, 2730), (-4998,
    1386, -6435)), 0, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0223 : BasePool := (.node gPool6p61_pool61Part0221
    gPool6p61_pool61Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0224 : BasePool := (.leaf ⟨((1725, 2610, -7650), (2142,
    7395, 3006), (7794,
    -2610, 867)), 0, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0225 : BasePool := (.leaf ⟨((-6185, 5440, 680), (2720,
    3935,
    -6740), (-4760, -4820,
    -4735)), 2, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0226 : BasePool := (.node gPool6p61_pool61Part0224
    gPool6p61_pool61Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0227 : BasePool := (.node gPool6p61_pool61Part0223
    gPool6p61_pool61Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0228 : BasePool := (.leaf ⟨((-185, -1420, 8140), (-8260,
    -185, -220),
    (220, -8140, -1415)), 3, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0229 : BasePool := (.leaf ⟨((-6905, -3940, 2260), (140,
    -4295, -7060), (4540,
    -5860, 3655)), 3, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0230 : BasePool := (.node gPool6p61_pool61Part0228
    gPool6p61_pool61Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0231 : BasePool := (.leaf ⟨((1415, 220, 8140), (-8140,
    -185,
    1420), (220,
    -8260, 185)), 4, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0232 : BasePool := (.leaf ⟨((-7347, 3654, 990), (3690,
    7395,
    90), (-846, 522,
    -8205)), 0, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0233 : BasePool := (.node gPool6p61_pool61Part0231
    gPool6p61_pool61Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0234 : BasePool := (.node gPool6p61_pool61Part0230
    gPool6p61_pool61Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0235 : BasePool := (.node gPool6p61_pool61Part0227
    gPool6p61_pool61Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0236 : BasePool := (.leaf ⟨((-1347, -7290, 3654), (8154,
    -1245,
    522), (90, 3690, 7395)), 0, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0237 : BasePool := (.leaf ⟨((819, 4050, -7158), (-8130,
    1485, -90), (1242,
    7050, 4131)), 0, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0238 : BasePool := (.node gPool6p61_pool61Part0236
    gPool6p61_pool61Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0239 : BasePool := (.leaf ⟨((-7395, 3654, 522), (3690,
    7347,
    846), (-90,
    990, -8205)), 0, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0240 : BasePool := (.leaf ⟨((-2115, -1758, -7794), (5310,
    5715, -2730), (5970,
    -5706, -333)), 0, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0241 : BasePool := (.node gPool6p61_pool61Part0239
    gPool6p61_pool61Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0242 : BasePool := (.node gPool6p61_pool61Part0238
    gPool6p61_pool61Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0243 : BasePool := (.leaf ⟨((41, 6488, 5120), (5800,
    3625,
    -4640),
    (-5888, 3616, -4535)), 1, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0244 : BasePool := (.leaf ⟨((4031, -7192, -580), (-7160,
    -3905, -1340),
    (892, 1156, -8135)), 1, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0245 : BasePool := (.node gPool6p61_pool61Part0243
    gPool6p61_pool61Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0246 : BasePool := (.leaf ⟨((-6049, -5620, 368), (2668,
    -3335, -7076),
    (4960, -5060, 4255)), 1, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0247 : BasePool := (.leaf ⟨((1145, 4340, -6940), (5996,
    -5215, -2272), (-5572,
    -4720, -3871)), 1, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0248 : BasePool := (.node gPool6p61_pool61Part0246
    gPool6p61_pool61Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0249 : BasePool := (.node gPool6p61_pool61Part0245
    gPool6p61_pool61Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0250 : BasePool := (.node gPool6p61_pool61Part0242
    gPool6p61_pool61Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0251 : BasePool := (.node gPool6p61_pool61Part0235
    gPool6p61_pool61Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0252 : BasePool := (.node gPool6p61_pool61Part0220
    gPool6p61_pool61Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0253 : BasePool := (.node gPool6p61_pool61Part0189
    gPool6p61_pool61Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0254 : BasePool := (.node gPool6p61_pool61Part0126
    gPool6p61_pool61Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0255 : BasePool := (.leaf ⟨((-8071, -1780, -28), (1172,
    -5215, -6304), (1340, -6160, 5345)), 1, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0256 : BasePool := (.leaf ⟨((-505, 5708, -5956), (4460,
    -4831, -5008), (-6940, -3520, -2785)), 1, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0257 : BasePool := (.node gPool6p61_pool61Part0255
    gPool6p61_pool61Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0258 : BasePool := (.leaf ⟨((1985, -904, -7972), (-7160,
    -3905, -1340), (-3620, 7228, -1721)), 1, 5, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0259 : BasePool := (.leaf ⟨((385, -6380, -5240), (7660,
    2233, -2156), (3080, -4756, 6017)), 1, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0260 : BasePool := (.node gPool6p61_pool61Part0258
    gPool6p61_pool61Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0261 : BasePool := (.node gPool6p61_pool61Part0257
    gPool6p61_pool61Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0262 : BasePool := (.leaf ⟨((-1145, 8140, 860), (692,
    -769,
    8200), (8156, 1208, -575)), 2, 1, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0263 : BasePool := (.leaf ⟨((575, 5800, -5860), (-4232,
    5249, 4780), (7076, 2668, 3335)), 3, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0264 : BasePool := (.node gPool6p61_pool61Part0262
    gPool6p61_pool61Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0265 : BasePool := (.leaf ⟨((-6649, -932, 4820), (4540,
    -4255, 5440), (1868, 7024, 3935)), 3, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0266 : BasePool := (.leaf ⟨((-2807, -3976, -6680),
    (-5176,
    -4343, 4760), (-5800, 5800, -1015)), 3, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0267 : BasePool := (.node gPool6p61_pool61Part0265
    gPool6p61_pool61Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0268 : BasePool := (.node gPool6p61_pool61Part0264
    gPool6p61_pool61Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0269 : BasePool := (.node gPool6p61_pool61Part0261
    gPool6p61_pool61Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0270 : BasePool := (.leaf ⟨((-479, 428, -8240), (1420,
    8135,
    340), (8128, -1396, -545)), 3,
    1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0271 : BasePool := (.leaf ⟨((2681, -7340, -2692), (-6092,
    -3745, 4144), (-4900, 640, -6625)), 3, 2,
    11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0272 : BasePool := (.node gPool6p61_pool61Part0270
    gPool6p61_pool61Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0273 : BasePool := (.leaf ⟨((-127, -680, -8236), (-3160,
    7615, -580), (7636, 3140, -377)), 3, 2,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0274 : BasePool := (.leaf ⟨((-2425, 5860, 5300), (6236,
    -1985, 5048), (4852, 5480, -3839)), 3, 2, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0275 : BasePool := (.node gPool6p61_pool61Part0273
    gPool6p61_pool61Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0276 : BasePool := (.node gPool6p61_pool61Part0272
    gPool6p61_pool61Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0277 : BasePool := (.leaf ⟨((3961, 6380, -3452), (-7052,
    2465, -3536), (-1700, 4640, 6625)),
    3, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0278 : BasePool := (.leaf ⟨((5921, -5300, -2272), (4628,
    2425, 6404), (-3440, -5860, 4705)), 3, 2,
    18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0279 : BasePool := (.node gPool6p61_pool61Part0277
    gPool6p61_pool61Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0280 : BasePool := (.leaf ⟨((2135, 5080, -6160), (-7640,
    -553, -3104), (-2320, 6496, 4553)), 3,
    5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0281 : BasePool := (.leaf ⟨((-3335, -7540, 580), (5620,
    -2047, 5704), (-5060, 2696, 5953)), 3, 5, 4,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0282 : BasePool := (.node gPool6p61_pool61Part0280
    gPool6p61_pool61Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0283 : BasePool := (.node gPool6p61_pool61Part0279
    gPool6p61_pool61Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0284 : BasePool := (.node gPool6p61_pool61Part0276
    gPool6p61_pool61Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0285 : BasePool := (.node gPool6p61_pool61Part0269
    gPool6p61_pool61Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0286 : BasePool := (.leaf ⟨((-3655, -4292, 6044), (-4540,
    -4031, -5608),
    (5860, -5800, -575)), 3, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0287 : BasePool := (.leaf ⟨((-7615, 1432, 2876), (-2920,
    1,
    -7732), (-1340,
    -8140, 505)), 3, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0288 : BasePool := (.node gPool6p61_pool61Part0286
    gPool6p61_pool61Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0289 : BasePool := (.leaf ⟨((-6335, 56, 5308), (4840,
    3455,
    5740), (-2180,
    7508, -2681)), 3, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0290 : BasePool := (.leaf ⟨((6215, -5060, 2020), (-4924,
    -3905, 5368), (-2332,
    -5240, -5951)), 4, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0291 : BasePool := (.node gPool6p61_pool61Part0289
    gPool6p61_pool61Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0292 : BasePool := (.node gPool6p61_pool61Part0288
    gPool6p61_pool61Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0293 : BasePool := (.leaf ⟨((6329, -5060, -1628), (-1628,
    -4255,
    6896), (-5060, -4960, -4255)), 4, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0294 : BasePool := (.leaf ⟨((5369, 6220, 892), (6092,
    -4865,
    -2744), (-1540, 2440, -7745)), 4, 2, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0295 : BasePool := (.node gPool6p61_pool61Part0293
    gPool6p61_pool61Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0296 : BasePool := (.leaf ⟨((-6215, 2540, 4820), (-5260,
    -4703, -4304), (1420, -6304, 5153)), 4, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0297 : BasePool := (.leaf ⟨((-7265, 2300, 3200), (-1180,
    -7673, 2836), (3760, 2036, 7073)), 4, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0298 : BasePool := (.node gPool6p61_pool61Part0296
    gPool6p61_pool61Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0299 : BasePool := (.node gPool6p61_pool61Part0295
    gPool6p61_pool61Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0300 : BasePool := (.node gPool6p61_pool61Part0292
    gPool6p61_pool61Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0301 : BasePool := (.leaf ⟨((6815,
    -4292, -1856), (-580, -4031, 7192), (-4640, -5800, -3625)), 4, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0302 : BasePool := (.leaf ⟨((2015, 5200,
    -6100), (-4400, 5975, 3640), (6700, 2360, 4225)), 3, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0303 : BasePool := (.node gPool6p61_pool61Part0301
    gPool6p61_pool61Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0304 : BasePool := (.leaf ⟨((1375, 6860,
    -4400), (8140, -1375, 400), (-400, -4400, -6985)), 3, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0305 : BasePool := (.leaf ⟨((185, 4780, -6740),
    (5660, -4985, -3380), (-6020, -4540, -3385)), 4, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0306 : BasePool := (.node gPool6p61_pool61Part0304
    gPool6p61_pool61Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0307 : BasePool := (.node gPool6p61_pool61Part0303
    gPool6p61_pool61Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0308 : BasePool := (.leaf ⟨((189,
    3402, -7530), (7098, 3789, 1890), (4230, -6510, -2835)), 0, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0309 : BasePool := (.leaf ⟨((1485, 8070,
    -990), (-4950, 99, -6618), (-6450, 1782, 4851)), 0, 5, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0310 : BasePool := (.node gPool6p61_pool61Part0308
    gPool6p61_pool61Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0311 : BasePool := (.leaf ⟨((-2825,
    -7400, -2360), (-6952, 1289, 4280), (-3464, 3448, -6665)), 1, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0312 : BasePool := (.leaf ⟨((575,
    -7076, 4232), (5860, 3335, 4780), (-5800, 2668, 5249)), 3, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0313 : BasePool := (.node gPool6p61_pool61Part0311
    gPool6p61_pool61Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0314 : BasePool := (.node gPool6p61_pool61Part0310
    gPool6p61_pool61Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0315 : BasePool := (.node gPool6p61_pool61Part0307
    gPool6p61_pool61Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0316 : BasePool := (.node gPool6p61_pool61Part0300
    gPool6p61_pool61Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0317 : BasePool := (.node gPool6p61_pool61Part0285
    gPool6p61_pool61Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0318 : BasePool := (.leaf ⟨((-6815, -4060, 2320), (2780,
    -6815, -3760), (3760, -2320, 6985)), 3, 0,
    1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0319 : BasePool := (.leaf ⟨((5575, -1700, -5860), (-3772,
    5279, -5120), (4796, 6128, 2785)), 2, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0320 : BasePool := (.node gPool6p61_pool61Part0318
    gPool6p61_pool61Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0321 : BasePool := (.leaf ⟨((1805, 874, -8018), (-2090,
    -7885, -1330), (-7790, 2318, -1501)), 4, 5, 0,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0322 : BasePool := (.leaf ⟨((-4365, -6930, 1110), (5970,
    -2979, 4878), (-3690, 3378, 6579)), 0, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0323 : BasePool := (.node gPool6p61_pool61Part0321
    gPool6p61_pool61Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0324 : BasePool := (.node gPool6p61_pool61Part0320
    gPool6p61_pool61Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0325 : BasePool := (.leaf ⟨((2465, 7424, -2668), (7760,
    -2785, -580), (-1420, -2332, -7801)), 1, 5,
    1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0326 : BasePool := (.leaf ⟨((-1345, 1240, -8060), (7192,
    4031, -580), (3844, -7108, -1735)), 4, 1, 6,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0327 : BasePool := (.node gPool6p61_pool61Part0325
    gPool6p61_pool61Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0328 : BasePool := (.leaf ⟨((-185, 6740, -4780), (-8140,
    673, 1264), (1420, 4736, 6623)), 4, 5, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0329 : BasePool := (.leaf ⟨((3591, 5700, 4788), (-3420,
    5985, -4560), (-6612, 0, 4959)), 0, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0330 : BasePool := (.node gPool6p61_pool61Part0328
    gPool6p61_pool61Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0331 : BasePool := (.node gPool6p61_pool61Part0327
    gPool6p61_pool61Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0332 : BasePool := (.node gPool6p61_pool61Part0324
    gPool6p61_pool61Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0333 : BasePool := (.leaf ⟨((-7801, 580, 2668), (2668,
    3335,
    7076), (-580, 7540, -3335)), 4,
    3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0334 : BasePool := (.leaf ⟨((1015, 1160, 8120), (5800,
    -5887, 116), (5800, 5684, -1537)), 4, 6, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0335 : BasePool := (.node gPool6p61_pool61Part0333
    gPool6p61_pool61Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0336 : BasePool := (.leaf ⟨((-6525, -4890, 1350), (-4350,
    6525, 2610), (-2610, 1350, -7725)), 0, 0,
    18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0337 : BasePool := (.leaf ⟨((-2233, -4060, -6844),
    (-6380,
    -3335, 4060), (-4756, 6380, -2233)), 1, 2,
    13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0338 : BasePool := (.node gPool6p61_pool61Part0336
    gPool6p61_pool61Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0339 : BasePool := (.node gPool6p61_pool61Part0335
    gPool6p61_pool61Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0340 : BasePool := (.leaf ⟨((-7315, -3230, 2090), (-3230,
    2717, -7106), (2090, -7106,
    -3667)), 3, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0341 : BasePool := (.leaf ⟨((-8189, -1102, 190), (190,
    -2755, -7790), (1102, -7714, 2755)),
    3, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0342 : BasePool := (.node gPool6p61_pool61Part0340
    gPool6p61_pool61Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0343 : BasePool := (.leaf ⟨((6061, 4750, 3002), (-1102,
    -3325, 7486), (5510, -5890, -1805)),
    2, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0344 : BasePool := (.leaf ⟨((5715, 3510, 4830), (-5310,
    6045, 1890), (-2730, -4410, 6435)), 0, 0,
    6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0345 : BasePool := (.node gPool6p61_pool61Part0343
    gPool6p61_pool61Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0346 : BasePool := (.node gPool6p61_pool61Part0342
    gPool6p61_pool61Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0347 : BasePool := (.node gPool6p61_pool61Part0339
    gPool6p61_pool61Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0348 : BasePool := (.node gPool6p61_pool61Part0332
    gPool6p61_pool61Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0349 : BasePool := (.leaf ⟨((-7395, -3690, -90), (2610,
    -5085, -5970),
    (2610, -5370, 5715)), 0, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0350 : BasePool := (.leaf ⟨((8135, 860, 1180), (-1420,
    6215,
    5260), (-340,
    -5380, 6265)), 2, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0351 : BasePool := (.node gPool6p61_pool61Part0349
    gPool6p61_pool61Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0352 : BasePool := (.leaf ⟨((3625, 640, 7400), (4640,
    -6625,
    -1700), (5800,
    4900, -3265)), 2, 0, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0353 : BasePool := (.leaf ⟨((5855, 5740, -1040), (-4460,
    3455, -6040), (-3760,
    4840, 5545)), 4, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0354 : BasePool := (.node gPool6p61_pool61Part0352
    gPool6p61_pool61Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0355 : BasePool := (.node gPool6p61_pool61Part0351
    gPool6p61_pool61Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0356 : BasePool := (.leaf ⟨((-5945, -4060, -4060), (-140,
    5945,
    -5740), (5740, -4060, -4345)), 4, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0357 : BasePool := (.leaf ⟨((-1865, -3760, -7120),
    (-7280,
    -2335,
    3140), (-3440, 6980, -2785)), 4, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0358 : BasePool := (.node gPool6p61_pool61Part0356
    gPool6p61_pool61Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0359 : BasePool := (.leaf ⟨((-2465, 3860, -6880), (-6380,
    -5215, -640), (-4640, 5120, 4535)), 4, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0360 : BasePool := (.leaf ⟨((-8105, -1040, 1240), (1040,
    1505,
    8060), (-1240, 8060, -1345)), 1, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0361 : BasePool := (.node gPool6p61_pool61Part0359
    gPool6p61_pool61Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0362 : BasePool := (.node gPool6p61_pool61Part0358
    gPool6p61_pool61Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0363 : BasePool := (.node gPool6p61_pool61Part0355
    gPool6p61_pool61Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0364 : BasePool := (.leaf ⟨((1495, 4960,
    6440), (-5440, -4255, 4540), (6040, -5060, 2495)), 2, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0365 : BasePool := (.leaf ⟨((7745, 1540,
    -2440), (-1660, 8095, -160), (2360, 640, 7895)), 3, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0366 : BasePool := (.node gPool6p61_pool61Part0364
    gPool6p61_pool61Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0367 : BasePool := (.leaf ⟨((-2785, 580,
    -7760), (-4540, -6815, 1120), (-6320, 4640, 2615)), 4, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0368 : BasePool := (.leaf ⟨((-5975, -5200,
    2360), (4400, -2015, 6700), (-3640, 6100, 4225)), 4, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0369 : BasePool := (.node gPool6p61_pool61Part0367
    gPool6p61_pool61Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0370 : BasePool := (.node gPool6p61_pool61Part0366
    gPool6p61_pool61Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0371 : BasePool := (.leaf ⟨((-4365, -5970, -3690), (3006,
    -5517, 5370), (-6342, 1494, 5085)), 0, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0372 : BasePool := (.leaf ⟨((2541, 738, 7830), (7038,
    3459,
    -2610), (-3510, 7470, 435)), 0, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0373 : BasePool := (.node gPool6p61_pool61Part0371
    gPool6p61_pool61Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0374 : BasePool := (.leaf ⟨((5085, 6510, -270), (6462,
    -4995, 1266), (834, -990, -8163)), 0, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0375 : BasePool := (.leaf ⟨((6525,
    1110, 4950), (-522, -7875, 2454), (5046, -2250, -6147)), 0, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0376 : BasePool := (.node gPool6p61_pool61Part0374
    gPool6p61_pool61Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0377 : BasePool := (.node gPool6p61_pool61Part0373
    gPool6p61_pool61Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0378 : BasePool := (.node gPool6p61_pool61Part0370
    gPool6p61_pool61Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0379 : BasePool := (.node gPool6p61_pool61Part0363
    gPool6p61_pool61Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0380 : BasePool := (.node gPool6p61_pool61Part0348
    gPool6p61_pool61Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0381 : BasePool := (.node gPool6p61_pool61Part0317
    gPool6p61_pool61Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0382 : BasePool := (.leaf ⟨((1245, 7290, 3690), (1782,
    -3885, 7074), (7974, -270,
    -2157)), 0, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0383 : BasePool := (.leaf ⟨((333, 5970, 5706), (7794,
    -2115,
    1758), (2730, 5310, -5715)),
    0, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0384 : BasePool := (.node gPool6p61_pool61Part0382
    gPool6p61_pool61Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0385 : BasePool := (.leaf ⟨((2785, 7120, 3140), (-3440,
    -1865, 7280), (6980, -3760, 2335)),
    2, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0386 : BasePool := (.leaf ⟨((-3745, -640, -7340), (-7360,
    -55, 3760), (-340, 8240, -545)), 2, 0,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0387 : BasePool := (.node gPool6p61_pool61Part0385
    gPool6p61_pool61Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0388 : BasePool := (.node gPool6p61_pool61Part0384
    gPool6p61_pool61Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0389 : BasePool := (.leaf ⟨((6003, 5454, -1590), (4350,
    -2925, 6390), (3654, -5478,
    -4995)), 0, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0390 : BasePool := (.leaf ⟨((3123, 7314, 2250), (7650,
    -2925, -1110), (-186, 2502,
    -7875)), 0, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0391 : BasePool := (.node gPool6p61_pool61Part0389
    gPool6p61_pool61Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0392 : BasePool := (.leaf ⟨((-6003, -4350, 3654), (-5454,
    2925, -5478), (1590,
    -6390, -4995)), 0, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0393 : BasePool := (.leaf ⟨((-2349, -3270, -7218), (7830,
    -2115, -1590), (-1218,
    -7290, 3699)), 0, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0394 : BasePool := (.node gPool6p61_pool61Part0392
    gPool6p61_pool61Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0395 : BasePool := (.node gPool6p61_pool61Part0391
    gPool6p61_pool61Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0396 : BasePool := (.node gPool6p61_pool61Part0388
    gPool6p61_pool61Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0397 : BasePool := (.leaf ⟨((1827, 6990, 4014), (6786,
    -3555, 3102), (4350, 2610, -6525)), 0, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0398 : BasePool := (.leaf ⟨((-621, 1890, -8022), (4830,
    -6435,
    -1890), (-6678, -4830, -621)), 0, 3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0399 : BasePool := (.node gPool6p61_pool61Part0397
    gPool6p61_pool61Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0400 : BasePool := (.leaf ⟨((-1245, -1422, -8046),
    (-5310,
    -6045, 1890), (-6210, 5454, -3)), 0, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0401 : BasePool := (.leaf ⟨((-8205, 666, 738), (90,
    -5613,
    6066),
    (990, 6030, 5565)), 0, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0402 : BasePool := (.node gPool6p61_pool61Part0400
    gPool6p61_pool61Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0403 : BasePool := (.node gPool6p61_pool61Part0399
    gPool6p61_pool61Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0404 : BasePool := (.leaf ⟨((-2205, -7578, -2454),
    (-3210,
    -1485, 7470), (-7290, 2946, -2547)), 0, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0405 : BasePool := (.leaf ⟨((7395, 2898, -2286), (-2610,
    7725, 1350), (2610, -486, 7827)), 0, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0406 : BasePool := (.node gPool6p61_pool61Part0404
    gPool6p61_pool61Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0407 : BasePool := (.leaf ⟨((-2335, -6880, -3940),
    (7840, -2615, -80), (-1180, -3760, 7265)), 1, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0408 : BasePool := (.leaf ⟨((-2115, -3870, -6990),
    (3426, 6093, -4410), (7218, -4026, 45)), 0, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0409 : BasePool := (.node gPool6p61_pool61Part0407
    gPool6p61_pool61Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0410 : BasePool := (.node gPool6p61_pool61Part0406
    gPool6p61_pool61Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0411 : BasePool := (.node gPool6p61_pool61Part0403
    gPool6p61_pool61Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0412 : BasePool := (.node gPool6p61_pool61Part0396
    gPool6p61_pool61Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0413 : BasePool := (.leaf ⟨((-915, -8190, -630), (-2898,
    915, -7686), (7686, -630, -2973)), 0, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0414 : BasePool := (.leaf ⟨((6525,
    2610, -4350), (-2082, -5085, -6174), (-4626, 5970, -3357)), 0, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0415 : BasePool := (.node gPool6p61_pool61Part0413
    gPool6p61_pool61Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0416 : BasePool := (.leaf ⟨((915, 630, 8190), (-7686,
    2973,
    630), (-2898, -7686, 915)), 0, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0417 : BasePool := (.leaf ⟨((-7395,
    -3690, 90), (-3654, 7347, 990), (-522, 846, -8205)), 0, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0418 : BasePool := (.node gPool6p61_pool61Part0416
    gPool6p61_pool61Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0419 : BasePool := (.node gPool6p61_pool61Part0415
    gPool6p61_pool61Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0420 : BasePool := (.leaf ⟨((-7101, 3618, -2190), (1218,
    -2349, -7830), (-4050, -7050, 1485)), 0, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0421 : BasePool := (.leaf ⟨((8211, 702, 630), (702, -861,
    -8190), (-630, 8190, -915)), 0, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0422 : BasePool := (.node gPool6p61_pool61Part0420
    gPool6p61_pool61Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0423 : BasePool := (.leaf ⟨((6237, 4134, 3510), (3510,
    -7155, 2190), (4134, -162, -7155)), 0, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0424 : BasePool := (.leaf ⟨((6147,
    2454, -4950), (2250, -7875, -1110), (-5046, -522, -6525)), 0, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0425 : BasePool := (.node gPool6p61_pool61Part0423
    gPool6p61_pool61Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0426 : BasePool := (.node gPool6p61_pool61Part0422
    gPool6p61_pool61Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0427 : BasePool := (.node gPool6p61_pool61Part0419
    gPool6p61_pool61Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0428 : BasePool := (.leaf ⟨((7389, -2502, 2730), (-3702,
    -5139, 5310), (90, -5970, -5715)), 0, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0429 : BasePool := (.leaf ⟨((-6861, -2502, 3870), (-3798,
    -861, -7290), (2610, -7830, -435)), 0, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0430 : BasePool := (.node gPool6p61_pool61Part0428
    gPool6p61_pool61Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0431 : BasePool := (.leaf ⟨((6525, -4350, 2610), (4626,
    3357, -5970), (2082, 6174, 5085)), 0, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0432 : BasePool := (.leaf ⟨((-6045, -5382, 1674), (-4410,
    6045, 3510), (-3510, 1674, -7293)), 0, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0433 : BasePool := (.node gPool6p61_pool61Part0431
    gPool6p61_pool61Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0434 : BasePool := (.node gPool6p61_pool61Part0430
    gPool6p61_pool61Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0435 : BasePool := (.leaf ⟨((-7725, -2898, -486), (-2610,
    7395, -2610), (1350, -2286, -7827)), 0,
    6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0436 : BasePool := (.leaf ⟨((-5619, 5670, 2142), (-5670,
    -3885, -4590), (-2142, -4590, 6531)), 0, 3,
    4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0437 : BasePool := (.node gPool6p61_pool61Part0435
    gPool6p61_pool61Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0438 : BasePool := (.leaf ⟨((-7725, 2250, 1890), (2934,
    5613, 5310), (162, 5634, -6045)), 0, 4,
    1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0439 : BasePool := (.leaf ⟨((-7587, 666, 3210), (-3270,
    -2115, -7290), (234, -7962, 2205)), 0, 4, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0440 : BasePool := (.node gPool6p61_pool61Part0438
    gPool6p61_pool61Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0441 : BasePool := (.node gPool6p61_pool61Part0437
    gPool6p61_pool61Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0442 : BasePool := (.node gPool6p61_pool61Part0434
    gPool6p61_pool61Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0443 : BasePool := (.node gPool6p61_pool61Part0427
    gPool6p61_pool61Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0444 : BasePool := (.node gPool6p61_pool61Part0412
    gPool6p61_pool61Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0445 : BasePool := (.leaf ⟨((5161, 4648, 4480), (-6440,
    4105, 3160),
    (-448, -5464, 6185)), 1, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0446 : BasePool := (.leaf ⟨((7199, 1532, -3760), (860,
    6905,
    4460), (3968,
    -4276, 5855)), 1, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0447 : BasePool := (.node gPool6p61_pool61Part0445
    gPool6p61_pool61Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0448 : BasePool := (.leaf ⟨((-6433, 2156, -4720), (844,
    -6983, -4340),
    (-5120, -3860, 5215)), 1, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0449 : BasePool := (.leaf ⟨((4417, 4456, 5380), (5656,
    -6017, 340), (4100,
    3500, -6265)), 1, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0450 : BasePool := (.node gPool6p61_pool61Part0448
    gPool6p61_pool61Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0451 : BasePool := (.node gPool6p61_pool61Part0447
    gPool6p61_pool61Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0452 : BasePool := (.leaf ⟨((4865, 3020, 5960), (6452,
    -4039, -3220),
    (1736, 6548, -4735)), 1, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0453 : BasePool := (.leaf ⟨((-4423, -5764, -3940), (164,
    4577, -6880), (6980,
    -3760, -2335)), 1, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0454 : BasePool := (.node gPool6p61_pool61Part0452
    gPool6p61_pool61Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0455 : BasePool := (.leaf ⟨((-2135, -1880, -7760), (2728,
    -7721, 1120),
    (-7504, -2272, 2615)), 1, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0456 : BasePool := (.leaf ⟨((-647, 5404, 6220), (7004,
    3647,
    -2440),
    (-4340, 5080, -4865)), 1, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0457 : BasePool := (.node gPool6p61_pool61Part0455
    gPool6p61_pool61Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0458 : BasePool := (.node gPool6p61_pool61Part0454
    gPool6p61_pool61Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0459 : BasePool := (.node gPool6p61_pool61Part0451
    gPool6p61_pool61Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0460 : BasePool := (.leaf ⟨((4417, 5380, 4456),
    (-4100, 6265, -3500), (-5656, -340, 6017)), 1, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0461 : BasePool := (.leaf ⟨((5161, 4480, 4648), (448,
    -6185, 5464), (6440, -3160, -4105)), 1, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0462 : BasePool := (.node gPool6p61_pool61Part0460
    gPool6p61_pool61Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0463 : BasePool := (.leaf ⟨((-6433, -4720, 2156),
    (5120, -5215, 3860), (-844, 4340, 6983)), 1, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0464 : BasePool := (.leaf ⟨((4423, 3940, 5764), (-6980,
    2335, 3760), (164, -6880, 4577)), 1, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0465 : BasePool := (.node gPool6p61_pool61Part0463
    gPool6p61_pool61Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0466 : BasePool := (.node gPool6p61_pool61Part0462
    gPool6p61_pool61Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0467 : BasePool := (.leaf ⟨((2209, 6880, 4012),
    (7888, -2465, -116), (1100, 3860, -7225)), 1, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0468 : BasePool := (.leaf ⟨((7969, 2080, -692), (2192,
    -7585, 2444), (-20, -2540, -7865)), 1, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0469 : BasePool := (.node gPool6p61_pool61Part0467
    gPool6p61_pool61Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0470 : BasePool := (.leaf ⟨((-5335, 5240, -3520),
    (-1144, -5335, -6208), (-6208, -3520, 4169)), 1, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0471 : BasePool := (.leaf ⟨((1543, 7900, 1876),
    (7780, -1985, 1960), (2324, 1400, -7807)), 1, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0472 : BasePool := (.node gPool6p61_pool61Part0470
    gPool6p61_pool61Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0473 : BasePool := (.node gPool6p61_pool61Part0469
    gPool6p61_pool61Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0474 : BasePool := (.node gPool6p61_pool61Part0466
    gPool6p61_pool61Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0475 : BasePool := (.node gPool6p61_pool61Part0459
    gPool6p61_pool61Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0476 : BasePool := (.leaf ⟨((-1961, -6320, -4952), (5552,
    2615, -5536), (5800, -4640, 3625)), 1, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0477 : BasePool := (.leaf ⟨((-7367, 1180, 3556), (-3140,
    2335, -7280), (-2044, -7840, -1633)), 1, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0478 : BasePool := (.node gPool6p61_pool61Part0476
    gPool6p61_pool61Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0479 : BasePool := (.leaf ⟨((7337, -2320, -3016), (3760,
    3415, 6520), (-584, -7160, 4087)), 1, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0480 : BasePool := (.leaf ⟨((8159, 140, -1312), (-812,
    -5945, -5684), (-1040, 5740, -5855)), 1, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0481 : BasePool := (.node gPool6p61_pool61Part0479
    gPool6p61_pool61Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0482 : BasePool := (.node gPool6p61_pool61Part0478
    gPool6p61_pool61Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0483 : BasePool := (.leaf ⟨((-6017, 4756, -3080), (-2156,
    2233, 7660), (5240, 6380, -385)), 1, 4,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0484 : BasePool := (.leaf ⟨((-3881, -6392, 3520), (-7160,
    4105, -440), (-1408, -3256, -7465)), 1, 4, 4,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0485 : BasePool := (.node gPool6p61_pool61Part0483
    gPool6p61_pool61Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0486 : BasePool := (.leaf ⟨((1543, 1876, 7900), (2324,
    -7807, 1400), (7780, 1960, -1985)), 1, 4, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0487 : BasePool := (.leaf ⟨((5249, 4568, 4460), (5800,
    -5825, -860), (2668, 3676, -6905)), 1, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0488 : BasePool := (.node gPool6p61_pool61Part0486
    gPool6p61_pool61Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0489 : BasePool := (.node gPool6p61_pool61Part0485
    gPool6p61_pool61Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0490 : BasePool := (.node gPool6p61_pool61Part0482
    gPool6p61_pool61Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0491 : BasePool := (.leaf ⟨((7969, -692, 2080), (-20,
    -7865,
    -2540), (2192, 2444, -7585)),
    1, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0492 : BasePool := (.leaf ⟨((4729, 5428, 4060), (6580,
    -4865, -1160), (1628, 3896, -7105)), 1, 4,
    9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0493 : BasePool := (.node gPool6p61_pool61Part0491
    gPool6p61_pool61Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0494 : BasePool := (.leaf ⟨((8159, -1312, 140), (-1040,
    -5855, 5740), (-812, -5684, -5945)), 1, 4,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0495 : BasePool := (.leaf ⟨((-7337, 3016, 2320), (-584,
    4087, -7160), (-3760, -6520, -3415)), 1, 4, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0496 : BasePool := (.node gPool6p61_pool61Part0494
    gPool6p61_pool61Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0497 : BasePool := (.node gPool6p61_pool61Part0493
    gPool6p61_pool61Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0498 : BasePool := (.leaf ⟨((7367, -3556, -1180), (2044,
    1633, 7840), (-3140, -7280, 2335)),
    1, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0499 : BasePool := (.leaf ⟨((-7511, 3448, -80), (-1160,
    -2345, 7840), (3248, 7136, 2615)), 1, 4,
    18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0500 : BasePool := (.node gPool6p61_pool61Part0498
    gPool6p61_pool61Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0501 : BasePool := (.leaf ⟨((-3935, -7232, 724), (7120,
    -4001, -1268), (1460, 20, 8135)), 1, 5,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0502 : BasePool := (.leaf ⟨((-1015, -8200, 200), (-8120,
    1033, 1144), (-1160, -56, -8183)), 1, 5, 7,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0503 : BasePool := (.node gPool6p61_pool61Part0501
    gPool6p61_pool61Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0504 : BasePool := (.node gPool6p61_pool61Part0500
    gPool6p61_pool61Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0505 : BasePool := (.node gPool6p61_pool61Part0497
    gPool6p61_pool61Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0506 : BasePool := (.node gPool6p61_pool61Part0490
    gPool6p61_pool61Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0507 : BasePool := (.node gPool6p61_pool61Part0475
    gPool6p61_pool61Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0508 : BasePool := (.node gPool6p61_pool61Part0444
    gPool6p61_pool61Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0509 : BasePool := (.node gPool6p61_pool61Part0381
    gPool6p61_pool61Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p61_pool61Part0510 : BasePool := (.node gPool6p61_pool61Part0254
    gPool6p61_pool61Part0509)

/-- Generated certificate root. -/
noncomputable def pool61 : BasePool := gPool6p61_pool61Part0510

theorem pool61_ok : poolValid 19 29 dirs19 dirs29 pool61 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
