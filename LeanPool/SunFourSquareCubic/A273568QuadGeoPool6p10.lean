/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p10 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool10` for the quad geo pool6p10 case. -/
noncomputable abbrev gPool6p10_pool10Part0000 : BasePool := (.leaf ⟨((-4553, 5104, 4640), (-5104,
    1247, -6380), (-4640, -6380, 2465)), 2, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0001 : BasePool := (.leaf ⟨((-7105, 3364, -2552), (-4060,
    -6815, 2320), (-1160, 3248, 7511)), 4, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0002 : BasePool := (.node gPool6p10_pool10Part0000
    gPool6p10_pool10Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0003 : BasePool := (.leaf ⟨((-3625, 232, 7424), (-5800,
    -5249, -2668), (4640, -6380, 2465)), 3, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0004 : BasePool := (.leaf ⟨((2465, 7888, 116), (2320,
    -841,
    7888), (7540, -2320, -2465)), 3, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0005 : BasePool := (.node gPool6p10_pool10Part0003
    gPool6p10_pool10Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0006 : BasePool := (.node gPool6p10_pool10Part0002
    gPool6p10_pool10Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0007 : BasePool := (.leaf ⟨((-7801, 2668, -580),
    (580, 3335, 7540), (2668, 7076, -3335)), 3, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0008 : BasePool := (.leaf ⟨((7511, -2320, 2552), (-3248,
    -6815, 3364), (1160, -4060, -7105)), 1, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0009 : BasePool := (.node gPool6p10_pool10Part0007
    gPool6p10_pool10Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0010 : BasePool := (.leaf ⟨((-7337, 2320, 3016), (2320,
    -2465, 7540), (3016, 7540, 1537)), 1, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0011 : BasePool := (.leaf ⟨((3335, 5684, 4988), (4060,
    -5945,
    4060), (6380, 812, -5191)), 1, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0012 : BasePool := (.node gPool6p10_pool10Part0010
    gPool6p10_pool10Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0013 : BasePool := (.node gPool6p10_pool10Part0009
    gPool6p10_pool10Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0014 : BasePool := (.node gPool6p10_pool10Part0006
    gPool6p10_pool10Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0015 : BasePool := (.leaf ⟨((-5235, -1530,
    -6210), (-270, -7965, 2190), (-6390, 1590, 4995)), 0, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0016 : BasePool := (.leaf ⟨((-2115, -6990, 3870),
    (1590, 3555, 7290), (-7830, 2610, 435)), 0, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0017 : BasePool := (.node gPool6p10_pool10Part0015
    gPool6p10_pool10Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0018 : BasePool := (.leaf ⟨((-6707, -190, 4826),
    (4750, 1235, 6650), (-874, 8170, -893)), 4, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0019 : BasePool := (.leaf ⟨((-7885, 2470, 190), (-2090,
    -6973, 3914), (1330, 3686, 7277)), 4, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0020 : BasePool := (.node gPool6p10_pool10Part0018
    gPool6p10_pool10Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0021 : BasePool := (.node gPool6p10_pool10Part0017
    gPool6p10_pool10Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0022 : BasePool := (.leaf ⟨((5795, -5510,
    -2090), (4598, 6061, -3230), (3686, 1102, 7315)), 4, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0023 : BasePool := (.leaf ⟨((-1235, 6650, -4750),
    (-2470, -4883, -6194), (-7790, 494, 2717)), 4, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0024 : BasePool := (.node gPool6p10_pool10Part0022
    gPool6p10_pool10Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0025 : BasePool := (.leaf ⟨((-45, -6990, 4410),
    (-1110, -4365, -6930), (8190, -630, -915)), 0, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0026 : BasePool := (.leaf ⟨((-2205, -6510, 4590),
    (3210, -5085, -5670), (7290, 270, 3885)), 0, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0027 : BasePool := (.node gPool6p10_pool10Part0025
    gPool6p10_pool10Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0028 : BasePool := (.node gPool6p10_pool10Part0024
    gPool6p10_pool10Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0029 : BasePool := (.node gPool6p10_pool10Part0021
    gPool6p10_pool10Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0030 : BasePool := (.node gPool6p10_pool10Part0014
    gPool6p10_pool10Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0031 : BasePool := (.leaf ⟨((-5491, 5890, 1862), (5662,
    5795, -1634), (-2470, 190, -7885)), 3, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0032 : BasePool := (.leaf ⟨((3885, 4590, -5670), (7290,
    -2205, 3210), (270, -6510, -5085)), 0, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0033 : BasePool := (.node gPool6p10_pool10Part0031
    gPool6p10_pool10Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0034 : BasePool := (.leaf ⟨((7155, 2610, 3210), (3510,
    -435,
    -7470), (-2190, 7830, -1485)), 0, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0035 : BasePool := (.leaf ⟨((-5795, -5510, -2090),
    (-4826,
    2755, 6118), (-3382, 5510, -5149)), 1, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0036 : BasePool := (.node gPool6p10_pool10Part0034
    gPool6p10_pool10Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0037 : BasePool := (.node gPool6p10_pool10Part0033
    gPool6p10_pool10Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0038 : BasePool := (.leaf ⟨((-7315, 266, 3838), (-3610,
    -3325, -6650), (1330, -7562, 3059)), 2, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0039 : BasePool := (.leaf ⟨((5453, -5054, -3610), (5054,
    6403, -1330), (3610, -1330, 7315)), 3, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0040 : BasePool := (.node gPool6p10_pool10Part0038
    gPool6p10_pool10Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0041 : BasePool := (.leaf ⟨((-6435, -1890, -4830),
    (-4410,
    6045, 3510), (2730, 5310, -5715)), 0, 0, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0042 : BasePool := (.leaf ⟨((-893, -4826, 6650), (874,
    -6707, -4750), (8170, 190, 1235)), 2, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0043 : BasePool := (.node gPool6p10_pool10Part0041
    gPool6p10_pool10Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0044 : BasePool := (.node gPool6p10_pool10Part0040
    gPool6p10_pool10Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0045 : BasePool := (.node gPool6p10_pool10Part0037
    gPool6p10_pool10Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0046 : BasePool := (.leaf ⟨((-7315, 2090, -3230), (2090,
    -3667, -7106), (-3230, -7106,
    2717)), 2, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0047 : BasePool := (.leaf ⟨((-4365, -3690, 5970), (6210,
    1245, 5310), (-3270, 7290, 2115)),
    0, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0048 : BasePool := (.node gPool6p10_pool10Part0046
    gPool6p10_pool10Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0049 : BasePool := (.leaf ⟨((-7155, 2610, -3210), (-3510,
    -435, 7470), (2190, 7830, 1485)),
    0, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0050 : BasePool := (.leaf ⟨((1245, 7290, -3690), (-5310,
    -2115, -5970), (-6210, 3270, 4365)), 0, 0,
    20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0051 : BasePool := (.node gPool6p10_pool10Part0049
    gPool6p10_pool10Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0052 : BasePool := (.node gPool6p10_pool10Part0048
    gPool6p10_pool10Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0053 : BasePool := (.leaf ⟨((-8095, -1540, -640), (1660,
    -7745, -2360), (-160, -2440,
    7895)), 1, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0054 : BasePool := (.leaf ⟨((3385, 7540, 20), (7420,
    -3335,
    1460), (1340, -580, -8135)), 2,
    0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0055 : BasePool := (.node gPool6p10_pool10Part0053
    gPool6p10_pool10Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0056 : BasePool := (.leaf ⟨((-6535, 3020, 4060), (1660,
    -4985, 6380), (4780, 5860, 3335)), 2,
    0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0057 : BasePool := (.leaf ⟨((8135, -1180, -860), (340,
    6265,
    -5380), (1420, 5260, 6215)), 2, 0, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0058 : BasePool := (.node gPool6p10_pool10Part0056
    gPool6p10_pool10Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0059 : BasePool := (.node gPool6p10_pool10Part0055
    gPool6p10_pool10Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0060 : BasePool := (.node gPool6p10_pool10Part0052
    gPool6p10_pool10Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0061 : BasePool := (.node gPool6p10_pool10Part0045
    gPool6p10_pool10Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0062 : BasePool := (.node gPool6p10_pool10Part0030
    gPool6p10_pool10Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0063 : BasePool := (.leaf ⟨((8135, 580, 1340), (-1460,
    3335,
    7420),
    (-20, -7540, 3385)), 3, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0064 : BasePool := (.leaf ⟨((-1985, -5480, 5860), (1960,
    -6185, -5120), (7780,
    160, 2785)), 1, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0065 : BasePool := (.node gPool6p10_pool10Part0063
    gPool6p10_pool10Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0066 : BasePool := (.leaf ⟨((6905, 4460, 860), (-1340,
    505,
    8140), (4340,
    -6940, 1145)), 1, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0067 : BasePool := (.leaf ⟨((8095, 1660, 160), (-1540,
    7745,
    -2440), (-640, 2360,
    7895)), 1, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0068 : BasePool := (.node gPool6p10_pool10Part0066
    gPool6p10_pool10Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0069 : BasePool := (.node gPool6p10_pool10Part0065
    gPool6p10_pool10Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0070 : BasePool := (.leaf ⟨((2015, 8000, -500), (8000,
    -1975, 640), (500,
    -640, -8225)), 2, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0071 : BasePool := (.leaf ⟨((2815, -1880, -7540), (7640,
    2135, 2320), (1420, -7760,
    2465)), 2, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0072 : BasePool := (.node gPool6p10_pool10Part0070
    gPool6p10_pool10Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0073 : BasePool := (.leaf ⟨((-1495, -6040, 5440), (-6440,
    -2495, -4540), (4960,
    -5060, -4255)), 2, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0074 : BasePool := (.leaf ⟨((-2825, -7640, 1400), (-2360,
    -575, -7900), (7400,
    -3100, -1985)), 2, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0075 : BasePool := (.node gPool6p10_pool10Part0073
    gPool6p10_pool10Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0076 : BasePool := (.node gPool6p10_pool10Part0072
    gPool6p10_pool10Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0077 : BasePool := (.node gPool6p10_pool10Part0069
    gPool6p10_pool10Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0078 : BasePool := (.leaf ⟨((8135, 1460, -20), (-580,
    3335,
    7540), (1340, -7420, 3385)), 2, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0079 : BasePool := (.leaf ⟨((-6265, -1180, 5260), (340,
    -8135, -1420),
    (5380, -860, 6215)), 2, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0080 : BasePool := (.node gPool6p10_pool10Part0078
    gPool6p10_pool10Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0081 : BasePool := (.leaf ⟨((7895, 2360, 640), (-2440,
    7745,
    1540),
    (-160, -1660, 8095)), 2, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0082 : BasePool := (.leaf ⟨((6815, -580, -4640), (1340,
    -7615, 2920),
    (-4480, -3160, -6185)), 2, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0083 : BasePool := (.node gPool6p10_pool10Part0081
    gPool6p10_pool10Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0084 : BasePool := (.node gPool6p10_pool10Part0080
    gPool6p10_pool10Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0085 : BasePool := (.leaf ⟨((3265, 1700, -7400), (4900,
    -6625, 640), (-5800, -4640, -3625)), 3, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0086 : BasePool := (.leaf ⟨((6815, -4640, -580), (-1120,
    -2615, 7760), (-4540, -6320, -2785)), 3, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0087 : BasePool := (.node gPool6p10_pool10Part0085
    gPool6p10_pool10Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0088 : BasePool := (.leaf ⟨((7255, -1960, 3440),
    (-1240, 5695, 5860), (-3760, -5660, 4705)), 4, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0089 : BasePool := (.leaf ⟨((-7175, 3500, -2140),
    (-4100, -6265, 3500), (-140, 4100, 7175)), 4, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0090 : BasePool := (.node gPool6p10_pool10Part0088
    gPool6p10_pool10Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0091 : BasePool := (.node gPool6p10_pool10Part0087
    gPool6p10_pool10Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0092 : BasePool := (.node gPool6p10_pool10Part0084
    gPool6p10_pool10Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0093 : BasePool := (.node gPool6p10_pool10Part0077
    gPool6p10_pool10Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0094 : BasePool := (.leaf ⟨((7945, -1960, 1160), (-1160,
    -7105, -4060), (1960, 3740, -7105)), 4, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0095 : BasePool := (.leaf ⟨((2785, 3140, -7120), (6980,
    2335, 3760), (3440, -7280, -1865)), 4, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0096 : BasePool := (.node gPool6p10_pool10Part0094
    gPool6p10_pool10Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0097 : BasePool := (.leaf ⟨((-1705, -7160, 3760), (-5240,
    3905, 5060), (-6160, -1340, -5345)), 4, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0098 : BasePool := (.leaf ⟨((7533, 2670, 2106), (3006,
    -2835, -7158), (-1590, 7290, -3555)), 0, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0099 : BasePool := (.node gPool6p10_pool10Part0097
    gPool6p10_pool10Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0100 : BasePool := (.node gPool6p10_pool10Part0096
    gPool6p10_pool10Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0101 : BasePool := (.leaf ⟨((-5715, 2610, 5370), (-4722,
    -6525, -1854), (3654, -4350, 6003)), 0, 3, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0102 : BasePool := (.leaf ⟨((-4995, -6390, -1590), (5478,
    -2925, -5454), (3654, -4350, 6003)), 0, 3, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0103 : BasePool := (.node gPool6p10_pool10Part0101
    gPool6p10_pool10Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0104 : BasePool := (.leaf ⟨((3555, 1590, -7290), (6282,
    -4995, 1974), (-4026, -6390, -3357)), 0, 3,
    11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0105 : BasePool := (.leaf ⟨((6525, -2610, -4350), (2082,
    -5085, 6174), (-4626, -5970, -3357)), 0, 3, 19,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0106 : BasePool := (.node gPool6p10_pool10Part0104
    gPool6p10_pool10Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0107 : BasePool := (.node gPool6p10_pool10Part0103
    gPool6p10_pool10Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0108 : BasePool := (.node gPool6p10_pool10Part0100
    gPool6p10_pool10Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0109 : BasePool := (.leaf ⟨((6003, 5370, -1854), (3654,
    -5715, -4722), (-4350, 2610,
    -6525)), 0, 3, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0110 : BasePool := (.leaf ⟨((6147, -5046, -2250), (-4950,
    -6525, 1110), (-2454, 522,
    -7875)), 0, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0111 : BasePool := (.node gPool6p10_pool10Part0109
    gPool6p10_pool10Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0112 : BasePool := (.leaf ⟨((3885, 270, -7290), (7074,
    -2157, 3690), (-1782,
    -7974, -1245)), 0, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0113 : BasePool := (.leaf ⟨((6003, -1854, 5370), (-4350,
    -6525, 2610), (3654,
    -4722, -5715)), 0, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0114 : BasePool := (.node gPool6p10_pool10Part0112
    gPool6p10_pool10Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0115 : BasePool := (.node gPool6p10_pool10Part0111
    gPool6p10_pool10Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0116 : BasePool := (.leaf ⟨((-3405, -4698, 5886), (-7290,
    435,
    -3870), (1890, -6786, -4323)), 0, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0117 : BasePool := (.leaf ⟨((1485, 7830, 2190), (-7050,
    2349, -3618),
    (-4050, -1218, 7101)), 0, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0118 : BasePool := (.node gPool6p10_pool10Part0116
    gPool6p10_pool10Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0119 : BasePool := (.leaf ⟨((3555, 6786, -3102), (6990,
    -1827,
    4014), (2610, -4350, -6525)), 0, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0120 : BasePool := (.leaf ⟨((-6435, -4830, -1890),
    (-1890,
    -621,
    8022), (-4830, 6678, -621)), 0, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0121 : BasePool := (.node gPool6p10_pool10Part0119
    gPool6p10_pool10Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0122 : BasePool := (.node gPool6p10_pool10Part0118
    gPool6p10_pool10Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0123 : BasePool := (.node gPool6p10_pool10Part0115
    gPool6p10_pool10Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0124 : BasePool := (.node gPool6p10_pool10Part0108
    gPool6p10_pool10Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0125 : BasePool := (.node gPool6p10_pool10Part0093
    gPool6p10_pool10Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0126 : BasePool := (.node gPool6p10_pool10Part0062
    gPool6p10_pool10Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0127 : BasePool := (.leaf ⟨((-6435, -462, 5166), (-1890,
    7875, -1650), (-4830, -2466, -6237)), 0, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0128 : BasePool := (.leaf ⟨((-6525, -1914, -4698),
    (-4950,
    4077, 5214), (1110, 6930, -4365)), 0, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0129 : BasePool := (.node gPool6p10_pool10Part0127
    gPool6p10_pool10Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0130 : BasePool := (.leaf ⟨((-4865, -1460, 6520), (-6220,
    3935, -3760), (-2440, -7120, -3415)), 1, 0, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0131 : BasePool := (.leaf ⟨((2345, 1160, -7840), (-3640,
    -7105, -2140), (-7040, 4060, -1505)), 1, 0, 17,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0132 : BasePool := (.node gPool6p10_pool10Part0130
    gPool6p10_pool10Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0133 : BasePool := (.node gPool6p10_pool10Part0129
    gPool6p10_pool10Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0134 : BasePool := (.leaf ⟨((4985, -2500, -6100), (1100,
    -7225, 3860), (-6500, -3140,
    -4025)), 1, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0135 : BasePool := (.leaf ⟨((1975, 7360, -3200), (-7360,
    2975, 2300), (3200, 2300,
    7265)), 1, 0, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0136 : BasePool := (.node gPool6p10_pool10Part0134
    gPool6p10_pool10Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0137 : BasePool := (.leaf ⟨((7945, 1960, 1160), (1160,
    -7105, 4060), (1960, -3740,
    -7105)), 2, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0138 : BasePool := (.leaf ⟨((3905, 5240, -5060), (7160,
    -1705, 3760), (1340, -6160,
    -5345)), 2, 0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0139 : BasePool := (.node gPool6p10_pool10Part0137
    gPool6p10_pool10Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0140 : BasePool := (.node gPool6p10_pool10Part0136
    gPool6p10_pool10Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0141 : BasePool := (.node gPool6p10_pool10Part0133
    gPool6p10_pool10Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0142 : BasePool := (.leaf ⟨((-2615, -7760, -1120), (6320,
    -2785,
    4540), (-4640, 580, 6815)), 2, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0143 : BasePool := (.leaf ⟨((-7175, -2140, -3500), (-140,
    7175, -4100),
    (4100, -3500, -6265)), 3, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0144 : BasePool := (.node gPool6p10_pool10Part0142
    gPool6p10_pool10Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0145 : BasePool := (.leaf ⟨((-3335, -7420, -1460), (7540,
    -3385,
    -20), (-580, -1340, 8135)), 3, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0146 : BasePool := (.leaf ⟨((7945, 1160, 1960), (1960,
    -7105, -3740),
    (1160, 4060, -7105)), 3, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0147 : BasePool := (.node gPool6p10_pool10Part0145
    gPool6p10_pool10Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0148 : BasePool := (.node gPool6p10_pool10Part0144
    gPool6p10_pool10Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0149 : BasePool := (.leaf ⟨((-1025, -1000, 8140), (-8200,
    265,
    -1000), (-140, -8200, -1025)), 3, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0150 : BasePool := (.leaf ⟨((-4985, -4540, 4780), (-3380,
    -3385,
    -6740), (5660, -6020, 185)), 3, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0151 : BasePool := (.node gPool6p10_pool10Part0149
    gPool6p10_pool10Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0152 : BasePool := (.leaf ⟨((-7615, 2920, 1340), (-3160,
    -6185, -4480), (-580, -4640, 6815)), 3, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0153 : BasePool := (.leaf ⟨((-4735, -3500, 5800), (6700,
    -1375, 4640), (-1000, 7360, 3625)), 4, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0154 : BasePool := (.node gPool6p10_pool10Part0152
    gPool6p10_pool10Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0155 : BasePool := (.node gPool6p10_pool10Part0151
    gPool6p10_pool10Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0156 : BasePool := (.node gPool6p10_pool10Part0148
    gPool6p10_pool10Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0157 : BasePool := (.node gPool6p10_pool10Part0141
    gPool6p10_pool10Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0158 : BasePool := (.leaf ⟨((7615, 680, 3140), (2360,
    -6665,
    -4280), (2180, 4840, -6335)), 4, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0159 : BasePool := (.leaf ⟨((-1375, -4640, 6700), (-7360,
    3625, 1000), (-3500, -5800, -4735)), 4, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0160 : BasePool := (.node gPool6p10_pool10Part0158
    gPool6p10_pool10Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0161 : BasePool := (.leaf ⟨((-7105, -1160, 4060), (3640,
    2345, 7040), (-2140, 7840, -1505)), 4, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0162 : BasePool := (.leaf ⟨((-6985, 2320, 3760), (-3760,
    -6815, -2780), (2320, -4060, 6815)), 4, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0163 : BasePool := (.node gPool6p10_pool10Part0161
    gPool6p10_pool10Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0164 : BasePool := (.node gPool6p10_pool10Part0160
    gPool6p10_pool10Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0165 : BasePool := (.leaf ⟨((-5975, -3640, 4400), (2360,
    4225, 6700), (-5200, 6100, -2015)), 4, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0166 : BasePool := (.leaf ⟨((-4865, -4120, -5260),
    (-5960,
    -265, 5720), (-3020, 7160, -2815)), 4, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0167 : BasePool := (.node gPool6p10_pool10Part0165
    gPool6p10_pool10Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0168 : BasePool := (.leaf ⟨((6335, -1160, -5180), (5080,
    -1015, 6440), (-1540, -8120, -65)), 4, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0169 : BasePool := (.leaf ⟨((6625, 1700, 4640), (-4900,
    3265, 5800), (-640, -7400, 3625)), 4, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0170 : BasePool := (.node gPool6p10_pool10Part0168
    gPool6p10_pool10Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0171 : BasePool := (.node gPool6p10_pool10Part0167
    gPool6p10_pool10Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0172 : BasePool := (.node gPool6p10_pool10Part0164
    gPool6p10_pool10Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0173 : BasePool := (.leaf ⟨((7895, -2360, 640), (2440,
    7745,
    -1540), (-160, 1660, 8095)), 4,
    0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0174 : BasePool := (.leaf ⟨((6185, 3160, 4480), (-2920,
    7615, -1340), (-4640, -580, 6815)), 4, 0, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0175 : BasePool := (.node gPool6p10_pool10Part0173
    gPool6p10_pool10Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0176 : BasePool := (.leaf ⟨((-7585, 2080, -2540), (-640,
    5335, 6280), (3220, 5960, -4735)), 4, 0,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0177 : BasePool := (.leaf ⟨((-6535, 1660, 4780), (3020,
    -4985, 5860), (4060, 6380, 3335)), 4, 0, 20,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0178 : BasePool := (.node gPool6p10_pool10Part0176
    gPool6p10_pool10Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0179 : BasePool := (.node gPool6p10_pool10Part0175
    gPool6p10_pool10Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0180 : BasePool := (.leaf ⟨((4131, 2670, -6642), (6030,
    2835, 4890), (3858, -7290, -531)), 0,
    2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0181 : BasePool := (.leaf ⟨((-189, 7530, -3402), (4230,
    -2835, -6510), (-7098, -1890, -3789)), 0, 2,
    6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0182 : BasePool := (.node gPool6p10_pool10Part0180
    gPool6p10_pool10Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0183 : BasePool := (.leaf ⟨((-5373, 2190, 5886), (-4014,
    -7155, -1002), (4830, -3510, 5715)), 0,
    2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0184 : BasePool := (.leaf ⟨((3069, 6450, -4158), (-7470,
    1485, -3210), (-1758, 4950, 6381)), 0, 2, 8,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0185 : BasePool := (.node gPool6p10_pool10Part0183
    gPool6p10_pool10Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0186 : BasePool := (.node gPool6p10_pool10Part0182
    gPool6p10_pool10Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0187 : BasePool := (.node gPool6p10_pool10Part0179
    gPool6p10_pool10Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0188 : BasePool := (.node gPool6p10_pool10Part0172
    gPool6p10_pool10Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0189 : BasePool := (.node gPool6p10_pool10Part0157
    gPool6p10_pool10Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0190 : BasePool := (.leaf ⟨((-1053, -7650, 2946), (354,
    2925, 7722),
    (-8190, 1110, -45)), 0, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0191 : BasePool := (.leaf ⟨((-5373, 4830, 4014), (5886,
    5715, 1002), (-2190,
    3510, -7155)), 0, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0192 : BasePool := (.node gPool6p10_pool10Part0190
    gPool6p10_pool10Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0193 : BasePool := (.leaf ⟨((3123, 6990, -3114), (-5886,
    45,
    -5802), (-4890,
    4410, 4995)), 0, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0194 : BasePool := (.leaf ⟨((7725, -2610, -1350), (2898,
    7395, 2286), (486, -2610,
    7827)), 0, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0195 : BasePool := (.node gPool6p10_pool10Part0193
    gPool6p10_pool10Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0196 : BasePool := (.node gPool6p10_pool10Part0192
    gPool6p10_pool10Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0197 : BasePool := (.leaf ⟨((-7965, -1590, -1530),
    (-1098,
    -2115, 7914),
    (-1914, 7830, 1827)), 0, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0198 : BasePool := (.leaf ⟨((8205, 990, -90), (738,
    -5565,
    6066), (666,
    -6030, -5613)), 0, 3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0199 : BasePool := (.node gPool6p10_pool10Part0197
    gPool6p10_pool10Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0200 : BasePool := (.leaf ⟨((1245, -7290, 3690), (-1782,
    -3885, -7074),
    (7974, 270, -2157)), 0, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0201 : BasePool := (.leaf ⟨((7725, -2610, 1350), (-1278,
    435, 8154), (-2646,
    -7830, 3)), 0, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0202 : BasePool := (.node gPool6p10_pool10Part0200
    gPool6p10_pool10Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0203 : BasePool := (.node gPool6p10_pool10Part0199
    gPool6p10_pool10Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0204 : BasePool := (.node gPool6p10_pool10Part0196
    gPool6p10_pool10Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0205 : BasePool := (.leaf ⟨((6525, 4890, -1350), (522,
    -2835,
    -7746), (-5046, 6030, -2547)), 0, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0206 : BasePool := (.leaf ⟨((-6003, 5454, 1590), (4350,
    2925,
    6390), (3654, 5478, -4995)), 0, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0207 : BasePool := (.node gPool6p10_pool10Part0205
    gPool6p10_pool10Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0208 : BasePool := (.leaf ⟨((-7101, 3618, 2190), (1218,
    -2349,
    7830), (4050, 7050, 1485)), 0, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0209 : BasePool := (.leaf ⟨((6525, -4950, 1110), (-5046,
    -6147, 2250),
    (-522, -2454, -7875)), 0, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0210 : BasePool := (.node gPool6p10_pool10Part0208
    gPool6p10_pool10Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0211 : BasePool := (.node gPool6p10_pool10Part0207
    gPool6p10_pool10Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0212 : BasePool := (.leaf ⟨((-7827, 2286, 1350), (-2610,
    -7395, -2610), (486, -2898, 7725)), 0, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0213 : BasePool := (.leaf ⟨((5715, -5370, -2610), (-3654,
    -6003,
    4350), (-4722, -1854, -6525)), 0, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0214 : BasePool := (.node gPool6p10_pool10Part0212
    gPool6p10_pool10Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0215 : BasePool := (.leaf ⟨((-3885, -5670, -4590),
    (-5994,
    -483, 5670), (-4158, 5994, -3885)), 0, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0216 : BasePool := (.leaf ⟨((2349, 1218, -7830), (7218,
    -3699,
    1590), (-3270, -7290, -2115)), 0, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0217 : BasePool := (.node gPool6p10_pool10Part0215
    gPool6p10_pool10Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0218 : BasePool := (.node gPool6p10_pool10Part0214
    gPool6p10_pool10Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0219 : BasePool := (.node gPool6p10_pool10Part0211
    gPool6p10_pool10Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0220 : BasePool := (.node gPool6p10_pool10Part0204
    gPool6p10_pool10Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0221 : BasePool := (.leaf ⟨((6723,
    -1914, -4410), (1350, -6525, 4890), (-4614, -4698, -4995)), 0, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0222 : BasePool := (.leaf ⟨((-7827,
    486, 2610), (-1350, -7725, -2610), (2286, -2898, 7395)), 0, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0223 : BasePool := (.node gPool6p10_pool10Part0221
    gPool6p10_pool10Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0224 : BasePool := (.leaf ⟨((6525,
    -4350, -2610), (-1854, -6003, 5370), (-4722, -3654, -5715)), 0, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0225 : BasePool := (.leaf ⟨((-1683,
    -4806, 6510), (-8070, 1485, -990), (-594, -6558, -4995)), 0, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0226 : BasePool := (.node gPool6p10_pool10Part0224
    gPool6p10_pool10Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0227 : BasePool := (.node gPool6p10_pool10Part0223
    gPool6p10_pool10Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0228 : BasePool := (.leaf ⟨((6867, -1806, 4230), (-4590,
    -2205, 6510), (-294, -7758, -2835)), 0, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0229 : BasePool := (.leaf ⟨((1485, 6558, -4806), (-990,
    4995, 6510), (8070, -594, 1683)), 0, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0230 : BasePool := (.node gPool6p10_pool10Part0228
    gPool6p10_pool10Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0231 : BasePool := (.leaf ⟨((-7875, -522, 2454), (1110,
    6525, 4950), (-2250, 5046, -6147)), 0, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0232 : BasePool := (.leaf ⟨((1725, 2142, -7794), (-2610,
    -7395, -2610), (-7650, 3006, -867)), 0, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0233 : BasePool := (.node gPool6p10_pool10Part0231
    gPool6p10_pool10Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0234 : BasePool := (.node gPool6p10_pool10Part0230
    gPool6p10_pool10Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0235 : BasePool := (.node gPool6p10_pool10Part0227
    gPool6p10_pool10Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0236 : BasePool := (.leaf ⟨((-4995, 3114, 5802), (4890,
    -3123, 5886), (4410, 6990, 45)), 0, 5, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0237 : BasePool := (.leaf ⟨((-5715, -2610, 5370), (4830,
    2349, 6282), (-3510, 7482, -99)), 0, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0238 : BasePool := (.node gPool6p10_pool10Part0236
    gPool6p10_pool10Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0239 : BasePool := (.leaf ⟨((-2835, -1890, 7530), (6510,
    3789, 3402), (-4230, 7098, 189)), 0, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0240 : BasePool := (.leaf ⟨((-7875, -462, -2466), (-1890,
    6435, 4830), (1650, 5166, -6237)), 0, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0241 : BasePool := (.node gPool6p10_pool10Part0239
    gPool6p10_pool10Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0242 : BasePool := (.node gPool6p10_pool10Part0238
    gPool6p10_pool10Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0243 : BasePool := (.leaf ⟨((-2835, -7530, -1890),
    (-4230,
    -189, 7098), (-6510, 3402, -3789)), 0,
    5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0244 : BasePool := (.leaf ⟨((1485, 8130, 90), (-4050,
    819,
    -7158), (-7050, 1242, 4131)), 0, 5, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0245 : BasePool := (.node gPool6p10_pool10Part0243
    gPool6p10_pool10Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0246 : BasePool := (.leaf ⟨((-7725, 666, -2862), (-2250,
    3837, 6966), (1890, 7290, -3405)), 0, 5,
    17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0247 : BasePool := (.leaf ⟨((2835, 2238, -7434), (-1890,
    7875, 1650), (7530, 1134, 3213)), 0, 6, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0248 : BasePool := (.node gPool6p10_pool10Part0246
    gPool6p10_pool10Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0249 : BasePool := (.node gPool6p10_pool10Part0245
    gPool6p10_pool10Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0250 : BasePool := (.node gPool6p10_pool10Part0242
    gPool6p10_pool10Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0251 : BasePool := (.node gPool6p10_pool10Part0235
    gPool6p10_pool10Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0252 : BasePool := (.node gPool6p10_pool10Part0220
    gPool6p10_pool10Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0253 : BasePool := (.node gPool6p10_pool10Part0189
    gPool6p10_pool10Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0254 : BasePool := (.node gPool6p10_pool10Part0126
    gPool6p10_pool10Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0255 : BasePool := (.leaf ⟨((-3885, -5670, -4590),
    (-5670, 5619, -2142), (4590, 2142, -6531)), 0, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0256 : BasePool := (.leaf ⟨((-1245, -7974, 1782),
    (-3690, 2157, 7074), (-7290, 270, -3885)), 0, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0257 : BasePool := (.node gPool6p10_pool10Part0255
    gPool6p10_pool10Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0258 : BasePool := (.leaf ⟨((-4995, -4614,
    -4698), (-4410, 6723, -1914), (4890, 1350, -6525)), 0, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0259 : BasePool := (.leaf ⟨((-4995, -5106,
    4158), (6210, -1917, 5106), (-2190, 6210, 4995)), 0, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0260 : BasePool := (.node gPool6p10_pool10Part0258
    gPool6p10_pool10Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0261 : BasePool := (.node gPool6p10_pool10Part0257
    gPool6p10_pool10Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0262 : BasePool := (.leaf ⟨((435, 1278, -8154), (2610,
    7725,
    1350), (7830, -2646, 3)), 0, 6, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0263 : BasePool := (.leaf ⟨((-6985,
    -2320, -3760), (3760, -6815, -2780), (-2320, -4060, 6815)), 1, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0264 : BasePool := (.node gPool6p10_pool10Part0262
    gPool6p10_pool10Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0265 : BasePool := (.leaf ⟨((6625, -1700, -4640), (4900,
    3265, 5800), (640, -7400, 3625)), 1, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0266 : BasePool := (.leaf ⟨((-6985, 4400, 400), (-400,
    -1375, 8140), (4400, 6860, 1375)), 2, 0, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0267 : BasePool := (.node gPool6p10_pool10Part0265
    gPool6p10_pool10Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0268 : BasePool := (.node gPool6p10_pool10Part0264
    gPool6p10_pool10Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0269 : BasePool := (.node gPool6p10_pool10Part0261
    gPool6p10_pool10Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0270 : BasePool := (.leaf ⟨((-4025, 3860, 6100), (-3140,
    -7225, 2500), (6500, -1100, 4985)), 3, 0,
    1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0271 : BasePool := (.leaf ⟨((-7255, 1960, 3440), (1240,
    -5695, 5860), (3760, 5660, 4705)), 3, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0272 : BasePool := (.node gPool6p10_pool10Part0270
    gPool6p10_pool10Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0273 : BasePool := (.leaf ⟨((7295, 2260, 3160), (3860,
    -3455, -6440), (-440, 7160, -4105)), 4, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0274 : BasePool := (.leaf ⟨((1985, -3620, -7160), (-4060,
    -6815, 2320), (-6920, 2960, -3415)), 4, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0275 : BasePool := (.node gPool6p10_pool10Part0273
    gPool6p10_pool10Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0276 : BasePool := (.node gPool6p10_pool10Part0272
    gPool6p10_pool10Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0277 : BasePool := (.leaf ⟨((-575, 2360, -7900), (7640,
    -2825, -1400), (-3100, -7400, -1985)), 4,
    0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0278 : BasePool := (.leaf ⟨((-7265, -3760, -1180), (80,
    -2615, 7840), (-3940, 6880, 2335)), 4, 0, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0279 : BasePool := (.node gPool6p10_pool10Part0277
    gPool6p10_pool10Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0280 : BasePool := (.leaf ⟨((7585, 140, -3280), (1420,
    -7585, 2960), (-2960, -3280, -6985)), 4, 0,
    12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0281 : BasePool := (.leaf ⟨((-3935, 2720, 6740), (5440,
    6185, 680), (-4820, 4760, -4735)), 4, 0, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0282 : BasePool := (.node gPool6p10_pool10Part0280
    gPool6p10_pool10Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0283 : BasePool := (.node gPool6p10_pool10Part0279
    gPool6p10_pool10Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0284 : BasePool := (.node gPool6p10_pool10Part0276
    gPool6p10_pool10Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0285 : BasePool := (.node gPool6p10_pool10Part0269
    gPool6p10_pool10Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0286 : BasePool := (.leaf ⟨((-6985, -4400, 400), (400,
    -1375, -8140), (4400,
    -6860, 1375)), 4, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0287 : BasePool := (.leaf ⟨((-2211, -6030, 5202), (990,
    -5565, -6030), (7902, -990,
    2211)), 0, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0288 : BasePool := (.node gPool6p10_pool10Part0286
    gPool6p10_pool10Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0289 : BasePool := (.leaf ⟨((-5571, -5970, -1278), (3870,
    -2115, -6990), (4722,
    -5310, 4221)), 0, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0290 : BasePool := (.leaf ⟨((5715, -3510, -4830), (1002,
    7155, -4014), (5886, 2190,
    5373)), 0, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0291 : BasePool := (.node gPool6p10_pool10Part0289
    gPool6p10_pool10Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0292 : BasePool := (.node gPool6p10_pool10Part0288
    gPool6p10_pool10Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0293 : BasePool := (.leaf ⟨((2979, 6930, -3378), (5970,
    -4365, -3690),
    (-4878, -1110, -6579)), 0, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0294 : BasePool := (.leaf ⟨((2979, 5970, -4878), (6930,
    -4365, -1110),
    (-3378, -3690, -6579)), 0, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0295 : BasePool := (.node gPool6p10_pool10Part0293
    gPool6p10_pool10Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0296 : BasePool := (.leaf ⟨((-2115, -1590, 7830), (1098,
    7965,
    1914), (-7914, 1530, -1827)), 0, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0297 : BasePool := (.leaf ⟨((-6861, 3870, 2502), (2610,
    -435, 7830),
    (3798, 7290, -861)), 0, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0298 : BasePool := (.node gPool6p10_pool10Part0296
    gPool6p10_pool10Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0299 : BasePool := (.node gPool6p10_pool10Part0295
    gPool6p10_pool10Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0300 : BasePool := (.node gPool6p10_pool10Part0292
    gPool6p10_pool10Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0301 : BasePool := (.leaf ⟨((8163, 990, 834), (1266,
    -4995, -6462), (-270, 6510, -5085)), 0, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0302 : BasePool := (.leaf ⟨((4995, 6390, -1590), (5478,
    -2925, 5454), (3654, -4350, -6003)), 0, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0303 : BasePool := (.node gPool6p10_pool10Part0301
    gPool6p10_pool10Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0304 : BasePool := (.leaf ⟨((-7155, 3210, 2610),
    (4122, 5085, 5046), (354, 5670, -6003)), 0, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0305 : BasePool := (.leaf ⟨((7725, -2610, -1350), (-1278,
    435, -8154), (2646, 7830, 3)), 0, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0306 : BasePool := (.node gPool6p10_pool10Part0304
    gPool6p10_pool10Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0307 : BasePool := (.node gPool6p10_pool10Part0303
    gPool6p10_pool10Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0308 : BasePool := (.leaf ⟨((7101, -3270, -2682),
    (-630, 4365, -6990), (4182, 6210, 3501)), 0, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0309 : BasePool := (.leaf ⟨((2349, 7050, -3618), (-7830,
    1485, -2190), (-1218, 4050, 7101)), 0, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0310 : BasePool := (.node gPool6p10_pool10Part0308
    gPool6p10_pool10Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0311 : BasePool := (.leaf ⟨((-6861, 2610, 3798),
    (-3870, 435, -7290), (-2502, -7830, 861)), 0, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0312 : BasePool := (.leaf ⟨((7677, -2730, -1386), (-1386,
    -6435, 4998), (-2730, -4410, -6435)), 0, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0313 : BasePool := (.node gPool6p10_pool10Part0311
    gPool6p10_pool10Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0314 : BasePool := (.node gPool6p10_pool10Part0310
    gPool6p10_pool10Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0315 : BasePool := (.node gPool6p10_pool10Part0307
    gPool6p10_pool10Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0316 : BasePool := (.node gPool6p10_pool10Part0300
    gPool6p10_pool10Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0317 : BasePool := (.node gPool6p10_pool10Part0285
    gPool6p10_pool10Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0318 : BasePool := (.leaf ⟨((-6381, -4950, 1758), (-3210,
    1485, -7470), (4158, -6450, -3069)), 0, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0319 : BasePool := (.leaf ⟨((3837, -2250, -6966), (666,
    -7725, 2862), (-7290, -1890, -3405)), 0, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0320 : BasePool := (.node gPool6p10_pool10Part0318
    gPool6p10_pool10Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0321 : BasePool := (.leaf ⟨((3885, 7290, 270), (1782,
    -1245,
    7974), (7074, -3690, -2157)), 0, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0322 : BasePool := (.leaf ⟨((1677, 4410, -6786), (-3114,
    -6045, -4698), (-7470, 3510, 435)), 0, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0323 : BasePool := (.node gPool6p10_pool10Part0321
    gPool6p10_pool10Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0324 : BasePool := (.node gPool6p10_pool10Part0320
    gPool6p10_pool10Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0325 : BasePool := (.leaf ⟨((-2979, -4878, 5970), (3378,
    -6579, -3690), (6930, 1110, 4365)), 0, 4,
    5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0326 : BasePool := (.leaf ⟨((819, 7758, -2730), (6942,
    819,
    4410), (4410, -2730, -6435)), 0, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0327 : BasePool := (.node gPool6p10_pool10Part0325
    gPool6p10_pool10Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0328 : BasePool := (.leaf ⟨((-3507, 2826, 6930), (4230,
    -5565, 4410), (6174, 5418, 915)), 0, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0329 : BasePool := (.leaf ⟨((5235, 6210, 1530), (-4050,
    4749, -5418), (-4950, 2682, 6051)), 0, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0330 : BasePool := (.node gPool6p10_pool10Part0328
    gPool6p10_pool10Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0331 : BasePool := (.node gPool6p10_pool10Part0327
    gPool6p10_pool10Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0332 : BasePool := (.node gPool6p10_pool10Part0324
    gPool6p10_pool10Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0333 : BasePool := (.leaf ⟨((5715, 4830, -3510), (2610,
    2349, 7482), (5370, -6282, 99)), 0,
    5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0334 : BasePool := (.leaf ⟨((6045, -162, 5634), (-1890,
    7725, 2250), (-5310, -2934, 5613)), 0, 5, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0335 : BasePool := (.node gPool6p10_pool10Part0333
    gPool6p10_pool10Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0336 : BasePool := (.leaf ⟨((-3885, -7290, -270), (7290,
    -3891, 162), (-270, -162, 8259)), 0, 5, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0337 : BasePool := (.leaf ⟨((-7875, -522, -2454), (1110,
    6525, -4950), (2250, -5046, -6147)), 0, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0338 : BasePool := (.node gPool6p10_pool10Part0336
    gPool6p10_pool10Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0339 : BasePool := (.node gPool6p10_pool10Part0335
    gPool6p10_pool10Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0340 : BasePool := (.leaf ⟨((-2115, 3870, 6990), (-5970,
    -5571, 1278), (5310, -4722, 4221)), 0, 6,
    1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0341 : BasePool := (.leaf ⟨((7395, 3006, 2142), (2610,
    -867,
    -7794), (-2610, 7650, -1725)), 0, 6, 1,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0342 : BasePool := (.node gPool6p10_pool10Part0340
    gPool6p10_pool10Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0343 : BasePool := (.leaf ⟨((-6435, 4998, 1386), (4410,
    6435, -2730), (-2730, -1386, -7677)), 0, 6,
    11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0344 : BasePool := (.leaf ⟨((-4995, -3654, -5478),
    (-1590,
    -6003, 5454), (-6390, 4350, 2925)), 0, 6, 12,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0345 : BasePool := (.node gPool6p10_pool10Part0343
    gPool6p10_pool10Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0346 : BasePool := (.node gPool6p10_pool10Part0342
    gPool6p10_pool10Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0347 : BasePool := (.node gPool6p10_pool10Part0339
    gPool6p10_pool10Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0348 : BasePool := (.node gPool6p10_pool10Part0332
    gPool6p10_pool10Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0349 : BasePool := (.leaf ⟨((-435, -6786, 4698), (-3870,
    4323, 5886), (-7290,
    -1890, -3405)), 0, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0350 : BasePool := (.leaf ⟨((-861, 7290, -3798), (7830,
    -435, -2610), (-2502,
    -3870, -6861)), 0, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0351 : BasePool := (.node gPool6p10_pool10Part0349
    gPool6p10_pool10Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0352 : BasePool := (.leaf ⟨((-5085, 3210, 5670), (-4122,
    -7155, 354),
    (5046, -2610, 6003)), 0, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0353 : BasePool := (.leaf ⟨((6867, -4590, 294), (1806,
    2205,
    -7758), (4230,
    6510, 2835)), 0, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0354 : BasePool := (.node gPool6p10_pool10Part0352
    gPool6p10_pool10Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0355 : BasePool := (.node gPool6p10_pool10Part0351
    gPool6p10_pool10Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0356 : BasePool := (.leaf ⟨((99, 3510, -7482), (-5370,
    5715,
    2610),
    (6282, 4830, 2349)), 0, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0357 : BasePool := (.leaf ⟨((4995, -4410, -4890), (-4614,
    -6723, 1350), (-4698,
    1914, -6525)), 0, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0358 : BasePool := (.node gPool6p10_pool10Part0356
    gPool6p10_pool10Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0359 : BasePool := (.leaf ⟨((-45, -5802, 5886), (-4410,
    4995, 4890), (-6990,
    -3114, -3123)), 0, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0360 : BasePool := (.leaf ⟨((8057, -1780, 476), (1460,
    4865,
    -6520), (1124, 6440,
    5057)), 1, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0361 : BasePool := (.node gPool6p10_pool10Part0359
    gPool6p10_pool10Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0362 : BasePool := (.node gPool6p10_pool10Part0358
    gPool6p10_pool10Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0363 : BasePool := (.node gPool6p10_pool10Part0355
    gPool6p10_pool10Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0364 : BasePool := (.leaf ⟨((2345, 7040, -3640), (-3776,
    -2345,
    -6968), (-6968, 3640, 2551)), 1, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0365 : BasePool := (.leaf ⟨((-3641, -6380, -3788), (3188,
    2465,
    -7216), (6700, -4640, 1375)), 1, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0366 : BasePool := (.node gPool6p10_pool10Part0364
    gPool6p10_pool10Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0367 : BasePool := (.leaf ⟨((6919, -2300, 3892), (-4508,
    -2975, 6256), (-340, -7360, -3745)), 1, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0368 : BasePool := (.leaf ⟨((7225, -3860, -1100), (3884,
    7295,
    -88), (1012, -440, 8191)), 1, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0369 : BasePool := (.node gPool6p10_pool10Part0367
    gPool6p10_pool10Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0370 : BasePool := (.node gPool6p10_pool10Part0366
    gPool6p10_pool10Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0371 : BasePool := (.leaf ⟨((-7519, 2720, -2092),
    (-592, 3935, 7244), (3380, 6740, -3385)), 1, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0372 : BasePool := (.leaf ⟨((-6815, -4640, 580), (4304,
    -6625, -2428), (1828, -1700, 7879)), 1, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0373 : BasePool := (.node gPool6p10_pool10Part0371
    gPool6p10_pool10Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0374 : BasePool := (.leaf ⟨((6313, 3760, 3784),
    (-4400, 6985, 400), (-3016, -2320, 7337)), 1, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0375 : BasePool := (.leaf ⟨((-6521, -5060, -428),
    (2428, -2495, -7496), (4460, -6040, 3455)), 1, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0376 : BasePool := (.node gPool6p10_pool10Part0374
    gPool6p10_pool10Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0377 : BasePool := (.node gPool6p10_pool10Part0373
    gPool6p10_pool10Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0378 : BasePool := (.node gPool6p10_pool10Part0370
    gPool6p10_pool10Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0379 : BasePool := (.node gPool6p10_pool10Part0363
    gPool6p10_pool10Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0380 : BasePool := (.node gPool6p10_pool10Part0348
    gPool6p10_pool10Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0381 : BasePool := (.node gPool6p10_pool10Part0317
    gPool6p10_pool10Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0382 : BasePool := (.leaf ⟨((7105, -1160, 4060), (-3896,
    -4865, 5428), (1628, -6580, -4729)), 1, 3,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0383 : BasePool := (.leaf ⟨((-7865, 1540, 2020), (-2044,
    65,
    -8008), (-1508, -8120, 319)), 1, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0384 : BasePool := (.node gPool6p10_pool10Part0382
    gPool6p10_pool10Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0385 : BasePool := (.leaf ⟨((-5767, -3100, -5044), (5860,
    -1985, -5480), (844, -7400, 3583)), 1, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0386 : BasePool := (.leaf ⟨((-4151, -7040, -1232),
    (-5632,
    2345, 5576), (-4400, 3640, -5975)), 1, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0387 : BasePool := (.node gPool6p10_pool10Part0385
    gPool6p10_pool10Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0388 : BasePool := (.node gPool6p10_pool10Part0384
    gPool6p10_pool10Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0389 : BasePool := (.leaf ⟨((-6983, -4340, 844), (-3860,
    5215, -5120), (2156, -4720, -6433)), 1, 3,
    11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0390 : BasePool := (.leaf ⟨((-7105, 3740, -1960), (3364,
    2695, -7052), (-2552, -6860, -3839)), 1, 3, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0391 : BasePool := (.node gPool6p10_pool10Part0389
    gPool6p10_pool10Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0392 : BasePool := (.leaf ⟨((5113, -3140, -5684), (-5180,
    -6335, -1160), (-3916, 4280, -5887)), 1,
    3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0393 : BasePool := (.leaf ⟨((-5545, -3760, -4840), (5456,
    -55, -6208), (2792, -7360, 2519)), 1, 3, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0394 : BasePool := (.node gPool6p10_pool10Part0392
    gPool6p10_pool10Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0395 : BasePool := (.node gPool6p10_pool10Part0391
    gPool6p10_pool10Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0396 : BasePool := (.node gPool6p10_pool10Part0388
    gPool6p10_pool10Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0397 : BasePool := (.leaf ⟨((2047, 7540, -2696), (5620,
    -3335, -5060), (-5704, -580,
    -5953)), 1, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0398 : BasePool := (.leaf ⟨((-4343, -6440, 2824), (-1880,
    -2135, -7760), (6776, -4720,
    -343)), 1, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0399 : BasePool := (.node gPool6p10_pool10Part0397
    gPool6p10_pool10Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0400 : BasePool := (.leaf ⟨((-7081, 680, 4208), (2008,
    -6665, 4456), (3760, 4840,
    5545)), 1, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0401 : BasePool := (.leaf ⟨((-6625, 4640, 1700), (-3536,
    -2465, -7052), (-3452, -6380,
    3961)), 1, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0402 : BasePool := (.node gPool6p10_pool10Part0400
    gPool6p10_pool10Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0403 : BasePool := (.node gPool6p10_pool10Part0399
    gPool6p10_pool10Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0404 : BasePool := (.leaf ⟨((3935, 6740, 2720), (7244,
    -3385, -2092),
    (-592, 3380, -7519)), 1, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0405 : BasePool := (.leaf ⟨((7745, -1660, 2360), (-1028,
    4729, 6700),
    (-2696, -6572, 4225)), 1, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0406 : BasePool := (.node gPool6p10_pool10Part0404
    gPool6p10_pool10Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0407 : BasePool := (.leaf ⟨((-6751, -2932, -3760), (-20,
    6535,
    -5060), (4768, -4124, -5345)), 1, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0408 : BasePool := (.leaf ⟨((-343, -8176, 1160), (-976,
    1193, 8120),
    (-8200, 200, -1015)), 1, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0409 : BasePool := (.node gPool6p10_pool10Part0407
    gPool6p10_pool10Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0410 : BasePool := (.node gPool6p10_pool10Part0406
    gPool6p10_pool10Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0411 : BasePool := (.node gPool6p10_pool10Part0403
    gPool6p10_pool10Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0412 : BasePool := (.node gPool6p10_pool10Part0396
    gPool6p10_pool10Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0413 : BasePool := (.leaf ⟨((7673, 2036,
    2300), (-2836, 7073, 3200), (-1180, -3760, 7265)), 1, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0414 : BasePool := (.leaf ⟨((-8135, 580, -1340),
    (892, -4031, -7160), (-1156, -7192, 3905)), 1, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0415 : BasePool := (.node gPool6p10_pool10Part0413
    gPool6p10_pool10Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0416 : BasePool := (.leaf ⟨((3335, -4780,
    -5860), (-2668, 5249, -5800), (7076, 4232, 575)), 1, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0417 : BasePool := (.leaf ⟨((-4031, -4292,
    5800), (-5380, 6215, 860), (-4808, -3356, -5825)), 1, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0418 : BasePool := (.node gPool6p10_pool10Part0416
    gPool6p10_pool10Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0419 : BasePool := (.node gPool6p10_pool10Part0415
    gPool6p10_pool10Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0420 : BasePool := (.leaf ⟨((7081, -4208, -680), (-3760,
    -5545, -4840), (2008, 4456, -6665)), 1, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0421 : BasePool := (.leaf ⟨((-6185, -5216, -1688),
    (-4640,
    3625, 5800), (-2920, 5288, -5641)), 1, 5, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0422 : BasePool := (.node gPool6p10_pool10Part0420
    gPool6p10_pool10Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0423 : BasePool := (.leaf ⟨((-6185, -2720, -4760), (2720,
    -7753, 896), (-4760, -896, 6697)), 1, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0424 : BasePool := (.leaf ⟨((2785, 5956, 5008), (6940,
    505,
    -4460), (-3520, 5708, -4831)), 1, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0425 : BasePool := (.node gPool6p10_pool10Part0423
    gPool6p10_pool10Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0426 : BasePool := (.node gPool6p10_pool10Part0422
    gPool6p10_pool10Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0427 : BasePool := (.node gPool6p10_pool10Part0419
    gPool6p10_pool10Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0428 : BasePool := (.leaf ⟨((6625, 4144, 2692), (640,
    3745,
    -7340), (-4900, 6092, 2681)), 1, 5, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0429 : BasePool := (.leaf ⟨((-3335, 580, 7540), (5860,
    5407,
    2176), (-4780, 6224, -2593)), 1, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0430 : BasePool := (.node gPool6p10_pool10Part0428
    gPool6p10_pool10Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0431 : BasePool := (.leaf ⟨((6335, 4280, 3140), (-1160,
    5887, -5684), (-5180, 3916, 5113)), 1, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0432 : BasePool := (.leaf ⟨((6265, -4100, -3500), (5380,
    4417, 4456), (-340, -5656, 6017)), 1, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0433 : BasePool := (.node gPool6p10_pool10Part0431
    gPool6p10_pool10Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0434 : BasePool := (.node gPool6p10_pool10Part0430
    gPool6p10_pool10Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0435 : BasePool := (.leaf ⟨((6535, -4196, -2828), (4060,
    7105, -1160), (3020, -472, 7679)), 1, 5,
    12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0436 : BasePool := (.leaf ⟨((-5975, -272, 5704), (-5200,
    3671, -5272), (-2360, -7400, -2825)), 1, 5, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0437 : BasePool := (.node gPool6p10_pool10Part0435
    gPool6p10_pool10Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0438 : BasePool := (.leaf ⟨((6815, 4640, -580), (2960,
    -3487, 6884), (3620, -5884, -4537)), 1, 5,
    17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0439 : BasePool := (.leaf ⟨((7255, 496, 3928), (-3760,
    -1705, 7160), (1240, -8072, -1271)), 1, 5, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0440 : BasePool := (.node gPool6p10_pool10Part0438
    gPool6p10_pool10Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0441 : BasePool := (.node gPool6p10_pool10Part0437
    gPool6p10_pool10Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0442 : BasePool := (.node gPool6p10_pool10Part0434
    gPool6p10_pool10Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0443 : BasePool := (.node gPool6p10_pool10Part0427
    gPool6p10_pool10Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0444 : BasePool := (.node gPool6p10_pool10Part0412
    gPool6p10_pool10Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0445 : BasePool := (.leaf ⟨((6665, -4456, -2008), (-4840,
    -5545,
    -3760), (680, 4208, -7081)), 1, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0446 : BasePool := (.leaf ⟨((-4865, -4568, 4876), (6680,
    -3199,
    3668), (-140, 6100, 5575)), 1, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0447 : BasePool := (.node gPool6p10_pool10Part0445
    gPool6p10_pool10Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0448 : BasePool := (.leaf ⟨((6665, 680, -4840), (-4840,
    2057,
    -6376), (680, 7976, 2057)), 1, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0449 : BasePool := (.leaf ⟨((-5335, -6304, -328), (-4640,
    3625, 5800),
    (-4280, 3928, -5879)), 1, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0450 : BasePool := (.node gPool6p10_pool10Part0448
    gPool6p10_pool10Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0451 : BasePool := (.node gPool6p10_pool10Part0447
    gPool6p10_pool10Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0452 : BasePool := (.leaf ⟨((-7745, 232, -2876), (-2360,
    -5249, 5932), (-1660, 6380, 4985)), 1, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0453 : BasePool := (.leaf ⟨((-7265, -80, 3940), (3200,
    4703,
    5996), (-2300, 6796, -4103)), 1, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0454 : BasePool := (.node gPool6p10_pool10Part0452
    gPool6p10_pool10Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0455 : BasePool := (.leaf ⟨((385, 7060, -4280), (8020,
    -1337,
    -1484), (-1960, -4084, -6913)), 1, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0456 : BasePool := (.leaf ⟨((6905, -2668, -3676), (-4460,
    -5249,
    -4568), (-860, 5800, -5825)), 1, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0457 : BasePool := (.node gPool6p10_pool10Part0455
    gPool6p10_pool10Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0458 : BasePool := (.node gPool6p10_pool10Part0454
    gPool6p10_pool10Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0459 : BasePool := (.node gPool6p10_pool10Part0451
    gPool6p10_pool10Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0460 : BasePool := (.leaf ⟨((-2345, -7136,
    3448), (-7840, 2615, 80), (-1160, -3248, -7511)), 1, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0461 : BasePool := (.leaf ⟨((-5855, -5216,
    -2612), (-3760, 545, 7340), (-4460, 6388, -2759)), 1, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0462 : BasePool := (.node gPool6p10_pool10Part0460
    gPool6p10_pool10Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0463 : BasePool := (.leaf ⟨((3335,
    7532, -676), (-6380, 3199, 4168), (4060, -1160, 7105)), 1, 6, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0464 : BasePool := (.leaf ⟨((2465, 3860,
    -6880), (-7540, -967, -3244), (-2320, 7244, 3233)), 1, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0465 : BasePool := (.node gPool6p10_pool10Part0463
    gPool6p10_pool10Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0466 : BasePool := (.node gPool6p10_pool10Part0462
    gPool6p10_pool10Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0467 : BasePool := (.leaf ⟨((-185, -7868, 2524), (-6020,
    -1601, -5432), (5660, -1960, -5695)), 1, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0468 : BasePool := (.leaf ⟨((8225, -784, 212), (640,
    7585,
    3220), (-500, -3188, 7609)), 1, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0469 : BasePool := (.node gPool6p10_pool10Part0467
    gPool6p10_pool10Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0470 : BasePool := (.leaf ⟨((-4345, -6412, -2884),
    (-6860,
    4609, 88), (1540, 2440, -7745)), 1, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0471 : BasePool := (.leaf ⟨((1705, 7888, -1784), (3760,
    841,
    7312), (7160, -2320, -3415)), 1, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0472 : BasePool := (.node gPool6p10_pool10Part0470
    gPool6p10_pool10Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0473 : BasePool := (.node gPool6p10_pool10Part0469
    gPool6p10_pool10Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0474 : BasePool := (.node gPool6p10_pool10Part0466
    gPool6p10_pool10Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0475 : BasePool := (.node gPool6p10_pool10Part0459
    gPool6p10_pool10Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0476 : BasePool := (.leaf ⟨((-6335, 1540, 5080), (-2180,
    6457, -4676), (-4840, -4924,
    -4543)), 1, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0477 : BasePool := (.leaf ⟨((-3593, -3080, 6776), (3080,
    -7465, -1760), (6776, 1760,
    4393)), 2, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0478 : BasePool := (.node gPool6p10_pool10Part0476
    gPool6p10_pool10Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0479 : BasePool := (.leaf ⟨((8033, 860, 1744), (580,
    -8135,
    1340), (1856, -1180,
    -7967)), 2, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0480 : BasePool := (.leaf ⟨((7295, -3160, 2260), (2824,
    7615, 1532), (-2668, -580, 7801)),
    2, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0481 : BasePool := (.node gPool6p10_pool10Part0479
    gPool6p10_pool10Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0482 : BasePool := (.node gPool6p10_pool10Part0478
    gPool6p10_pool10Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0483 : BasePool := (.leaf ⟨((-7711, -400, -2948), (2848,
    1375, -7636), (860, -8140,
    -1145)), 2, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0484 : BasePool := (.leaf ⟨((7265, -3940, -80), (3716,
    6905,
    -2612), (1312, 2260, 7841)),
    2, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0485 : BasePool := (.node gPool6p10_pool10Part0483
    gPool6p10_pool10Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0486 : BasePool := (.leaf ⟨((1495, 5440, -6040), (2176,
    -6185, -5032), (-7832, -680,
    -2551)), 2, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0487 : BasePool := (.leaf ⟨((-6815, 4060, -2320), (196,
    4345, 7028), (4672, 5740, -3679)),
    2, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0488 : BasePool := (.node gPool6p10_pool10Part0486
    gPool6p10_pool10Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0489 : BasePool := (.node gPool6p10_pool10Part0485
    gPool6p10_pool10Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0490 : BasePool := (.node gPool6p10_pool10Part0482
    gPool6p10_pool10Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0491 : BasePool := (.leaf ⟨((71, 8060, 1828), (5828,
    -1345,
    5704), (5860,
    1240, -5695)), 2, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0492 : BasePool := (.leaf ⟨((-7871, -680, -2428), (-328,
    -7615, 3196), (-2500, 3140,
    7225)), 2, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0493 : BasePool := (.node gPool6p10_pool10Part0491
    gPool6p10_pool10Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0494 : BasePool := (.leaf ⟨((6209, -5080, -1988), (-5288,
    -4865, -4084), (1340,
    4340, -6905)), 2, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0495 : BasePool := (.leaf ⟨((3641, -340, -7412), (-7412,
    -545, -3616), (-340, 8240,
    -545)), 2, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0496 : BasePool := (.node gPool6p10_pool10Part0494
    gPool6p10_pool10Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0497 : BasePool := (.node gPool6p10_pool10Part0493
    gPool6p10_pool10Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0498 : BasePool := (.leaf ⟨((-5767, -5860, 844), (3100,
    -1985, 7400),
    (-5044, 5480, 3583)), 2, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0499 : BasePool := (.leaf ⟨((7105, 1960, 3740), (-3944,
    5695, 4508), (-1508,
    -5660, 5831)), 2, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0500 : BasePool := (.node gPool6p10_pool10Part0498
    gPool6p10_pool10Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0501 : BasePool := (.leaf ⟨((-6913, 4280, -1484), (-1960,
    -385, 8020),
    (4084, 7060, 1337)), 2, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0502 : BasePool := (.leaf ⟨((-3655, -2260, 7060), (-1964,
    -7295, -3352),
    (7148, -3160, 2689)), 2, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0503 : BasePool := (.node gPool6p10_pool10Part0501
    gPool6p10_pool10Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0504 : BasePool := (.node gPool6p10_pool10Part0500
    gPool6p10_pool10Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0505 : BasePool := (.node gPool6p10_pool10Part0497
    gPool6p10_pool10Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0506 : BasePool := (.node gPool6p10_pool10Part0490
    gPool6p10_pool10Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0507 : BasePool := (.node gPool6p10_pool10Part0475
    gPool6p10_pool10Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0508 : BasePool := (.node gPool6p10_pool10Part0444
    gPool6p10_pool10Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0509 : BasePool := (.node gPool6p10_pool10Part0381
    gPool6p10_pool10Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p10_pool10Part0510 : BasePool := (.node gPool6p10_pool10Part0254
    gPool6p10_pool10Part0509)

/-- Generated certificate root. -/
noncomputable def pool10 : BasePool := gPool6p10_pool10Part0510

theorem pool10_ok : poolValid 19 29 dirs19 dirs29 pool10 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
