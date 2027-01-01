/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p14 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool14` for the quad geo pool6p14 case. -/
noncomputable abbrev gPool6p14_pool14_part_0000 : BasePool := (.leaf ⟨((-1827, 7830, 1914), (1914,
    -1485, 7902), (7830, 2190, -1485)), 0, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0001 : BasePool := (.leaf ⟨((3501, -6990, -2682), (6210,
    4365,
    -3270), (4182, -630, 7101)), 0, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0002 : BasePool := (.node gPool6p14_pool14_part_0000
    gPool6p14_pool14_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0003 : BasePool := (.leaf ⟨((2349, -7050, -3618), (7830,
    1485, 2190), (-1218, -4050, 7101)), 0, 2, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0004 : BasePool := (.leaf ⟨((-3459, -2610, 7038), (-7470,
    435,
    -3510), (738, -7830, -2541)), 0, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0005 : BasePool := (.node gPool6p14_pool14_part_0003
    gPool6p14_pool14_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0006 : BasePool := (.node gPool6p14_pool14_part_0002
    gPool6p14_pool14_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0007 : BasePool := (.leaf ⟨((-5571, -5970, 1278),
    (3870, -2115, 6990), (-4722, 5310, 4221)), 0, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0008 : BasePool := (.leaf ⟨((5565, -990, 6030), (-738,
    -8205, -666), (6066, -90, -5613)), 0, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0009 : BasePool := (.node gPool6p14_pool14_part_0007
    gPool6p14_pool14_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0010 : BasePool := (.leaf ⟨((6003, -4350, -3654),
    (-1854, -6525, 4722), (-5370, -2610, -5715)), 0, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0011 : BasePool := (.leaf ⟨((-7587, -3210, 666),
    (-234, 2205, 7962), (-3270, 7290, -2115)), 0, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0012 : BasePool := (.node gPool6p14_pool14_part_0010
    gPool6p14_pool14_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0013 : BasePool := (.node gPool6p14_pool14_part_0009
    gPool6p14_pool14_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0014 : BasePool := (.node gPool6p14_pool14_part_0006
    gPool6p14_pool14_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0015 : BasePool := (.leaf ⟨((4749, -6210, -2682), (4050,
    5235, -4950), (5418, 1530, 6051)), 0, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0016 : BasePool := (.leaf ⟨((2541, -7830, -738), (3510,
    435,
    7470), (-7038, -2610, 3459)), 0, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0017 : BasePool := (.node gPool6p14_pool14_part_0015
    gPool6p14_pool14_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0018 : BasePool := (.leaf ⟨((4131, 6030, -3858), (-2670,
    -2835, -7290), (-6642, 4890, 531)), 0, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0019 : BasePool := (.leaf ⟨((6525, -5046, -522), (-4950,
    -6147, -2454), (1110, 2250, -7875)), 0, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0020 : BasePool := (.node gPool6p14_pool14_part_0018
    gPool6p14_pool14_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0021 : BasePool := (.node gPool6p14_pool14_part_0017
    gPool6p14_pool14_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0022 : BasePool := (.leaf ⟨((-4995, 3114, -5802), (4890,
    -3123, -5886), (-4410, -6990, 45)), 0, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0023 : BasePool := (.leaf ⟨((-8205, 846, 522), (990,
    7347,
    3654), (-90, 3690, -7395)), 0, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0024 : BasePool := (.node gPool6p14_pool14_part_0022
    gPool6p14_pool14_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0025 : BasePool := (.leaf ⟨((6525, -4014, 3102), (4350,
    1827, -6786), (2610, 6990, 3555)), 0, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0026 : BasePool := (.leaf ⟨((-2835, 4230, 6510), (-7530,
    189, -3402), (-1890, -7098, 3789)), 0, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0027 : BasePool := (.node gPool6p14_pool14_part_0025
    gPool6p14_pool14_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0028 : BasePool := (.node gPool6p14_pool14_part_0024
    gPool6p14_pool14_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0029 : BasePool := (.node gPool6p14_pool14_part_0021
    gPool6p14_pool14_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0030 : BasePool := (.node gPool6p14_pool14_part_0014
    gPool6p14_pool14_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0031 : BasePool := (.leaf ⟨((3555, -4878, -5646), (6990,
    4365, 630), (2610, -5046, 6003)),
    0, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0032 : BasePool := (.leaf ⟨((-3885, 7290, -270), (-7290,
    -3891, -162), (-270, 162, 8259)), 0, 6,
    20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0033 : BasePool := (.node gPool6p14_pool14_part_0031
    gPool6p14_pool14_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0034 : BasePool := (.leaf ⟨((5715, -3510, 4830), (5310,
    6045, -1890), (-2730, 4410, 6435)), 0,
    0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0035 : BasePool := (.leaf ⟨((5825, -5800, -860), (200,
    -1015, 8200), (-5860, -5800, -575)), 2, 0, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0036 : BasePool := (.node gPool6p14_pool14_part_0034
    gPool6p14_pool14_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0037 : BasePool := (.node gPool6p14_pool14_part_0033
    gPool6p14_pool14_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0038 : BasePool := (.leaf ⟨((6905, 860, -4460), (4340,
    1145,
    6940), (1340, -8140, 505)), 2,
    0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0039 : BasePool := (.leaf ⟨((-8135, -1340, -580), (-20,
    3385, -7540), (1460, -7420, -3335)), 2, 0, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0040 : BasePool := (.node gPool6p14_pool14_part_0038
    gPool6p14_pool14_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0041 : BasePool := (.leaf ⟨((-2135, 2320, 7640), (7760,
    2465, 1420), (-1880, 7540, -2815)), 2, 0, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0042 : BasePool := (.leaf ⟨((55, -8240, -640), (3760,
    -545,
    7340), (-7360, -340, 3745)), 2, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0043 : BasePool := (.node gPool6p14_pool14_part_0041
    gPool6p14_pool14_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0044 : BasePool := (.node gPool6p14_pool14_part_0040
    gPool6p14_pool14_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0045 : BasePool := (.node gPool6p14_pool14_part_0037
    gPool6p14_pool14_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0046 : BasePool := (.leaf ⟨((2495, -4540, -6440), (5060,
    -4255, 4960), (-6040, -5440,
    1495)), 2, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0047 : BasePool := (.leaf ⟨((-4705, 3440, 5860), (-3760,
    -7255, 1240), (5660, -1960,
    5695)), 2, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0048 : BasePool := (.node gPool6p14_pool14_part_0046
    gPool6p14_pool14_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0049 : BasePool := (.leaf ⟨((5545, -1040, -6040), (-3760,
    5855, -4460), (4840,
    5740, 3455)), 2, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0050 : BasePool := (.leaf ⟨((6535, 4820, 1540), (-5060,
    6215, 2020), (20, -2540,
    7865)), 3, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0051 : BasePool := (.node gPool6p14_pool14_part_0049
    gPool6p14_pool14_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0052 : BasePool := (.node gPool6p14_pool14_part_0048
    gPool6p14_pool14_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0053 : BasePool := (.leaf ⟨((-7775, -2800, -140), (-2800,
    7735, 800),
    (-140, 800, -8225)), 3, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0054 : BasePool := (.leaf ⟨((5975, 3640, 4400), (-2360,
    -4225, 6700), (5200,
    -6100, -2015)), 3, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0055 : BasePool := (.node gPool6p14_pool14_part_0053
    gPool6p14_pool14_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0056 : BasePool := (.leaf ⟨((4705, -3760, -5660), (3440,
    7255, -1960),
    (5860, -1240, 5695)), 3, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0057 : BasePool := (.leaf ⟨((-2785, -3440, 6980), (-7120,
    -1865, -3760),
    (3140, -7280, -2335)), 3, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0058 : BasePool := (.node gPool6p14_pool14_part_0056
    gPool6p14_pool14_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0059 : BasePool := (.node gPool6p14_pool14_part_0055
    gPool6p14_pool14_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0060 : BasePool := (.node gPool6p14_pool14_part_0052
    gPool6p14_pool14_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0061 : BasePool := (.node gPool6p14_pool14_part_0045
    gPool6p14_pool14_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0062 : BasePool := (.node gPool6p14_pool14_part_0030
    gPool6p14_pool14_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0063 : BasePool := (.leaf ⟨((-6535,
    4060, -3020), (4780, 3335, -5860), (-1660, -6380, -4985)), 4, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0064 : BasePool := (.leaf ⟨((4735, -5800,
    3500), (1000, -3625, -7360), (6700, 4640, -1375)), 4, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0065 : BasePool := (.node gPool6p14_pool14_part_0063
    gPool6p14_pool14_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0066 : BasePool := (.leaf ⟨((-7105,
    -1160, 4060), (-1960, 7945, -1160), (-3740, -1960, -7105)), 4, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0067 : BasePool := (.leaf ⟨((6215, 2020,
    -5060), (-2540, 7865, 20), (4820, 1540, 6535)), 4, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0068 : BasePool := (.node gPool6p14_pool14_part_0066
    gPool6p14_pool14_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0069 : BasePool := (.node gPool6p14_pool14_part_0065
    gPool6p14_pool14_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0070 : BasePool := (.leaf ⟨((5855,
    -1040, 5740), (-3760, 5545, 4840), (-4460, -6040, 3455)), 4, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0071 : BasePool := (.leaf ⟨((5545,
    -4840, -3760), (6040, 3455, 4460), (-1040, -5740, 5855)), 4, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0072 : BasePool := (.node gPool6p14_pool14_part_0070
    gPool6p14_pool14_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0073 : BasePool := (.leaf ⟨((2825, -2360, -7400), (-7640,
    575, -3100), (1400, 7900, -1985)), 4, 0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0074 : BasePool := (.leaf ⟨((-5517, 1494, 5970), (5370,
    5085, 3690), (-3006, 6342, -4365)), 0, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0075 : BasePool := (.node gPool6p14_pool14_part_0073
    gPool6p14_pool14_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0076 : BasePool := (.node gPool6p14_pool14_part_0072
    gPool6p14_pool14_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0077 : BasePool := (.node gPool6p14_pool14_part_0069
    gPool6p14_pool14_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0078 : BasePool := (.leaf ⟨((5565, -6030, -990), (-6066,
    -5613, 90), (-738, 666, -8205)), 0, 1, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0079 : BasePool := (.leaf ⟨((3069, -4158, -6450), (-1758,
    6381, -4950), (7470, 3210, 1485)), 0, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0080 : BasePool := (.node gPool6p14_pool14_part_0078
    gPool6p14_pool14_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0081 : BasePool := (.leaf ⟨((8253, 354, 270), (270,
    -7965,
    2190), (354, -2178, -7965)), 0, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0082 : BasePool := (.leaf ⟨((7389, 2502, 2730), (3702,
    -5139, -5310), (90, 5970, -5715)), 0, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0083 : BasePool := (.node gPool6p14_pool14_part_0081
    gPool6p14_pool14_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0084 : BasePool := (.node gPool6p14_pool14_part_0080
    gPool6p14_pool14_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0085 : BasePool := (.leaf ⟨((1725, -7650, -2610), (7794,
    867, 2610), (-2142, -3006, 7395)), 0, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0086 : BasePool := (.leaf ⟨((-5613, 6066, 90), (6030,
    5565,
    990), (666, 738, -8205)), 0, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0087 : BasePool := (.node gPool6p14_pool14_part_0085
    gPool6p14_pool14_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0088 : BasePool := (.leaf ⟨((3501, -2682, -6990), (4182,
    7101, -630), (6210, -3270, 4365)), 0, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0089 : BasePool := (.leaf ⟨((-6867, 1494, 4350), (-3210,
    -7155, -2610), (3294, -3858, 6525)), 0, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0090 : BasePool := (.node gPool6p14_pool14_part_0088
    gPool6p14_pool14_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0091 : BasePool := (.node gPool6p14_pool14_part_0087
    gPool6p14_pool14_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0092 : BasePool := (.node gPool6p14_pool14_part_0084
    gPool6p14_pool14_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0093 : BasePool := (.node gPool6p14_pool14_part_0077
    gPool6p14_pool14_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0094 : BasePool := (.leaf ⟨((-4365, 630, 6990), (5046,
    6003,
    2610), (-4878, 5646, -3555)),
    0, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0095 : BasePool := (.leaf ⟨((2157, -7974, 270), (-3690,
    -1245, -7290), (7074, 1782, -3885)), 0, 1,
    17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0096 : BasePool := (.node gPool6p14_pool14_part_0094
    gPool6p14_pool14_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0097 : BasePool := (.leaf ⟨((7155, -3210, 2610), (1494,
    6867, 4350), (-3858, -3294, 6525)), 0, 1,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0098 : BasePool := (.leaf ⟨((4995, -4410, -4890), (-5802,
    -45, -5886), (3114, 6990, -3123)), 0, 2, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0099 : BasePool := (.node gPool6p14_pool14_part_0097
    gPool6p14_pool14_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0100 : BasePool := (.node gPool6p14_pool14_part_0096
    gPool6p14_pool14_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0101 : BasePool := (.leaf ⟨((-6147, -4950, 2454), (-5046,
    6525, 522), (-2250, -1110, -7875)),
    0, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0102 : BasePool := (.leaf ⟨((-7965, -2190, -270), (2178,
    -7965, 354), (-354, 270, 8253)), 0, 2, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0103 : BasePool := (.node gPool6p14_pool14_part_0101
    gPool6p14_pool14_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0104 : BasePool := (.leaf ⟨((-7395, 90, 3690), (-522,
    -8205,
    -846), (3654, -990, 7347)), 0, 2, 6,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0105 : BasePool := (.leaf ⟨((-3357, 7290, 1974), (-4026,
    -3555, 6282), (6390, 1590, 4995)), 0, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0106 : BasePool := (.node gPool6p14_pool14_part_0104
    gPool6p14_pool14_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0107 : BasePool := (.node gPool6p14_pool14_part_0103
    gPool6p14_pool14_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0108 : BasePool := (.node gPool6p14_pool14_part_0100
    gPool6p14_pool14_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0109 : BasePool := (.leaf ⟨((-2211, 6030, 5202), (-990,
    -5565, 6030), (7902, 990, 2211)), 0,
    2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0110 : BasePool := (.leaf ⟨((7875, -1890, 1650), (-462,
    -6435, -5166), (2466, 4830, -6237)), 0, 2, 8,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0111 : BasePool := (.node gPool6p14_pool14_part_0109
    gPool6p14_pool14_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0112 : BasePool := (.leaf ⟨((3555, -7290, 1590), (7158,
    2835, -3006), (2106, 2670, 7533)), 0, 2, 10,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0113 : BasePool := (.leaf ⟨((-2211, 990, 7902), (-6030,
    -5565, -990), (5202, -6030, 2211)), 0, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0114 : BasePool := (.node gPool6p14_pool14_part_0112
    gPool6p14_pool14_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0115 : BasePool := (.node gPool6p14_pool14_part_0111
    gPool6p14_pool14_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0116 : BasePool := (.leaf ⟨((7347, 3690, 846), (3654,
    -7395,
    522), (990, -90, -8205)), 0, 2, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0117 : BasePool := (.leaf ⟨((5715, 5310, -2730), (-1758,
    -2115, -7794), (-5706, 5970, -333)), 0, 2, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0118 : BasePool := (.node gPool6p14_pool14_part_0116
    gPool6p14_pool14_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0119 : BasePool := (.leaf ⟨((6525, 4890, -1350), (4698,
    -4995, 4614), (1914, -4410, -6723)), 0, 2,
    18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0120 : BasePool := (.leaf ⟨((-45, -8190, -1110), (8238,
    45,
    -666), (666, -1110, 8163)), 0, 2, 19,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0121 : BasePool := (.node gPool6p14_pool14_part_0119
    gPool6p14_pool14_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0122 : BasePool := (.node gPool6p14_pool14_part_0118
    gPool6p14_pool14_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0123 : BasePool := (.node gPool6p14_pool14_part_0115
    gPool6p14_pool14_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0124 : BasePool := (.node gPool6p14_pool14_part_0108
    gPool6p14_pool14_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0125 : BasePool := (.node gPool6p14_pool14_part_0093
    gPool6p14_pool14_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0126 : BasePool := (.node gPool6p14_pool14_part_0062
    gPool6p14_pool14_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0127 : BasePool := (.leaf ⟨((-1245, 3690, 7290), (-522,
    -7395, 3654), (8154, 90, 1347)), 0, 2, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0128 : BasePool := (.leaf ⟨((-8163, -1110, 666), (666,
    45,
    8238),
    (-1110, 8190, 45)), 0, 2, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0129 : BasePool := (.node gPool6p14_pool14_part_0127
    gPool6p14_pool14_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0130 : BasePool := (.leaf ⟨((4269, -6390, -3042), (4950,
    5235, -4050),
    (5058, 270, 6531)), 0, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0131 : BasePool := (.leaf ⟨((6531, -4590, 2142), (-4590,
    -3885, 5670), (-2142,
    -5670, -5619)), 0, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0132 : BasePool := (.node gPool6p14_pool14_part_0130
    gPool6p14_pool14_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0133 : BasePool := (.node gPool6p14_pool14_part_0129
    gPool6p14_pool14_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0134 : BasePool := (.leaf ⟨((-2541, 3510, 7038), (-7830,
    -435,
    -2610), (-738, -7470, 3459)), 0, 3, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0135 : BasePool := (.leaf ⟨((5613, -2250, -5634), (-2934,
    -7725, 162),
    (-5310, 1890, -6045)), 0, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0136 : BasePool := (.node gPool6p14_pool14_part_0134
    gPool6p14_pool14_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0137 : BasePool := (.leaf ⟨((-7155, 2190, -3510), (-162,
    -7155,
    -4134), (-4134, -3510, 6237)), 0, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0138 : BasePool := (.leaf ⟨((6909, 4410, -1062), (4230,
    -5565,
    4410), (1638, -4230, -6909)), 0, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0139 : BasePool := (.node gPool6p14_pool14_part_0137
    gPool6p14_pool14_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0140 : BasePool := (.node gPool6p14_pool14_part_0136
    gPool6p14_pool14_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0141 : BasePool := (.node gPool6p14_pool14_part_0133
    gPool6p14_pool14_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0142 : BasePool := (.leaf ⟨((-3, -7830,
    -2646), (-8154, 435, -1278), (1350, 2610, -7725)), 0, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0143 : BasePool := (.leaf ⟨((333, -2730, -7794),
    (-5706, -5715, 1758), (-5970, 5310, -2115)), 0, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0144 : BasePool := (.node gPool6p14_pool14_part_0142
    gPool6p14_pool14_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0145 : BasePool := (.leaf ⟨((7155, 2610,
    3210), (-3858, 6525, 3294), (-1494, -4350, 6867)), 0, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0146 : BasePool := (.leaf ⟨((8109, 1590, -162),
    (-1530, 7965, 1590), (462, -1530, 8109)), 0, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0147 : BasePool := (.node gPool6p14_pool14_part_0145
    gPool6p14_pool14_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0148 : BasePool := (.node gPool6p14_pool14_part_0144
    gPool6p14_pool14_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0149 : BasePool := (.leaf ⟨((-1245,
    8154, -522), (-7290, -1347, -3654), (-3690, -90, 7395)), 0, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0150 : BasePool := (.leaf ⟨((-7725, 162,
    2934), (-1890, 6045, -5310), (-2250, -5634, -5613)), 0, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0151 : BasePool := (.node gPool6p14_pool14_part_0149
    gPool6p14_pool14_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0152 : BasePool := (.leaf ⟨((5235,
    -4950, 4050), (6390, 4269, -3042), (-270, 5058, 6531)), 0, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0153 : BasePool := (.leaf ⟨((-7155, -1002,
    -4014), (-3510, 5715, 4830), (2190, 5886, -5373)), 0, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0154 : BasePool := (.node gPool6p14_pool14_part_0152
    gPool6p14_pool14_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0155 : BasePool := (.node gPool6p14_pool14_part_0151
    gPool6p14_pool14_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0156 : BasePool := (.node gPool6p14_pool14_part_0148
    gPool6p14_pool14_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0157 : BasePool := (.node gPool6p14_pool14_part_0141
    gPool6p14_pool14_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0158 : BasePool := (.leaf ⟨((-1485, 7902, 1914), (-2190,
    1485, -7830), (-7830, -1914, 1827)), 0, 6, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0159 : BasePool := (.leaf ⟨((2205, -6942, 3906), (4590,
    -2205, -6510), (6510, 3906, 3267)), 0, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0160 : BasePool := (.node gPool6p14_pool14_part_0158
    gPool6p14_pool14_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0161 : BasePool := (.leaf ⟨((7155, -3858, 1494), (2610,
    6525, 4350), (-3210, -3294, 6867)), 0, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0162 : BasePool := (.leaf ⟨((-2835, 7746, 522), (6030,
    2547,
    -5046), (-4890, -1350, -6525)), 0, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0163 : BasePool := (.node gPool6p14_pool14_part_0161
    gPool6p14_pool14_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0164 : BasePool := (.node gPool6p14_pool14_part_0160
    gPool6p14_pool14_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0165 : BasePool := (.leaf ⟨((8095, -160, -1660), (640,
    7895,
    2360), (1540, -2440, 7745)), 4, 0, 19,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0166 : BasePool := (.leaf ⟨((7533, -2106, 2670), (1590,
    -3555, -7290), (3006, 7158, -2835)), 0, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0167 : BasePool := (.node gPool6p14_pool14_part_0165
    gPool6p14_pool14_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0168 : BasePool := (.leaf ⟨((6003, 3654, -4350), (1590,
    4995, 6390), (5454, -5478, 2925)), 0, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0169 : BasePool := (.leaf ⟨((5613, 5634, -2250), (5310,
    -6045, -1890), (-2934, -162, -7725)), 0, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0170 : BasePool := (.node gPool6p14_pool14_part_0168
    gPool6p14_pool14_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0171 : BasePool := (.node gPool6p14_pool14_part_0167
    gPool6p14_pool14_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0172 : BasePool := (.node gPool6p14_pool14_part_0164
    gPool6p14_pool14_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0173 : BasePool := (.leaf ⟨((3699, -7218, -1590), (-1218,
    -2349, 7830), (-7290, -3270,
    -2115)), 0, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0174 : BasePool := (.leaf ⟨((6435, 4830, 1890), (5166,
    -6237, -1650), (462, 2466, -7875)),
    0, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0175 : BasePool := (.node gPool6p14_pool14_part_0173
    gPool6p14_pool14_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0176 : BasePool := (.leaf ⟨((-6003, -2610, 5046), (354,
    7155, 4122), (-5670, 3210, -5085)),
    0, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0177 : BasePool := (.leaf ⟨((-8163, 1110, 666), (-666,
    45,
    -8238), (-1110, -8190, 45)), 0, 2, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0178 : BasePool := (.node gPool6p14_pool14_part_0176
    gPool6p14_pool14_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0179 : BasePool := (.node gPool6p14_pool14_part_0175
    gPool6p14_pool14_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0180 : BasePool := (.leaf ⟨((4323, -3870, -5886), (-6786,
    -435, -4698), (1890, 7290,
    -3405)), 0, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0181 : BasePool := (.leaf ⟨((6867, 3210, -3294), (1494,
    -7155, -3858), (-4350, 2610,
    -6525)), 0, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0182 : BasePool := (.node gPool6p14_pool14_part_0180
    gPool6p14_pool14_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0183 : BasePool := (.leaf ⟨((7725, -1890, 2250), (-2862,
    -3405, 6966), (-666,
    -7290, -3837)), 0, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0184 : BasePool := (.leaf ⟨((-5517, 5970, -1494), (-3006,
    -4365, -6342), (-5370,
    -3690, 5085)), 0, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0185 : BasePool := (.node gPool6p14_pool14_part_0183
    gPool6p14_pool14_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0186 : BasePool := (.node gPool6p14_pool14_part_0182
    gPool6p14_pool14_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0187 : BasePool := (.node gPool6p14_pool14_part_0179
    gPool6p14_pool14_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0188 : BasePool := (.node gPool6p14_pool14_part_0172
    gPool6p14_pool14_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0189 : BasePool := (.node gPool6p14_pool14_part_0157
    gPool6p14_pool14_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0190 : BasePool := (.leaf ⟨((-7725, -1890,
    2250), (-162, -6045, -5634), (2934, -5310, 5613)), 0, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0191 : BasePool := (.leaf ⟨((7965, 2190, -270),
    (-2178, 7965, 354), (354, -270, 8253)), 0, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0192 : BasePool := (.node gPool6p14_pool14_part_0190
    gPool6p14_pool14_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0193 : BasePool := (.leaf ⟨((-3213, 7530, 1134),
    (-7434, -2835, -2238), (-1650, -1890, 7875)), 0, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0194 : BasePool := (.leaf ⟨((6237, 4830, -2466),
    (5166, -6435, 462), (-1650, -1890, -7875)), 0, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0195 : BasePool := (.node gPool6p14_pool14_part_0193
    gPool6p14_pool14_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0196 : BasePool := (.node gPool6p14_pool14_part_0192
    gPool6p14_pool14_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0197 : BasePool := (.leaf ⟨((-2835,
    6510, 4230), (7758, 2205, 1806), (294, 4590, -6867)), 0, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0198 : BasePool := (.leaf ⟨((3459, -7470,
    738), (-2610, -435, 7830), (-7038, -3510, -2541)), 0, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0199 : BasePool := (.node gPool6p14_pool14_part_0197
    gPool6p14_pool14_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0200 : BasePool := (.leaf ⟨((2205,
    -6510, -4590), (-7758, -2835, 294), (-1806, 4230, -6867)), 0, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0201 : BasePool := (.leaf ⟨((-4803,
    -4950, 4554), (-4554, -1725, -6678), (4950, -6390, -1725)), 0, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0202 : BasePool := (.node gPool6p14_pool14_part_0200
    gPool6p14_pool14_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0203 : BasePool := (.node gPool6p14_pool14_part_0199
    gPool6p14_pool14_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0204 : BasePool := (.node gPool6p14_pool14_part_0196
    gPool6p14_pool14_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0205 : BasePool := (.leaf ⟨((-3027, -270, 7686), (5886,
    5235, 2502), (-4950, 6390, -1725)), 0, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0206 : BasePool := (.leaf ⟨((3123, -2250, -7314), (186,
    -7875, 2502), (-7650, -1110, -2925)), 0, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0207 : BasePool := (.node gPool6p14_pool14_part_0205
    gPool6p14_pool14_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0208 : BasePool := (.leaf ⟨((-7101, -630, -4182), (3270,
    4365, -6210), (2682, -6990, -3501)), 0, 3, 20,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0209 : BasePool := (.leaf ⟨((4365, -5214, -4698), (-6930,
    -4077, -1914), (-1110, 4950, -6525)), 0, 6, 3,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0210 : BasePool := (.node gPool6p14_pool14_part_0208
    gPool6p14_pool14_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0211 : BasePool := (.node gPool6p14_pool14_part_0207
    gPool6p14_pool14_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0212 : BasePool := (.leaf ⟨((7965, -1530, 1590), (1590,
    8109, -162), (-1530, 462, 8109)), 0,
    6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0213 : BasePool := (.leaf ⟨((-5565, -6066, 738), (-6030,
    5613, 666), (-990, -90, -8205)), 0, 6, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0214 : BasePool := (.node gPool6p14_pool14_part_0212
    gPool6p14_pool14_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0215 : BasePool := (.leaf ⟨((-1245, 1782, 7974), (7290,
    3885, 270), (-3690, 7074, -2157)), 0, 6, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0216 : BasePool := (.leaf ⟨((5085, -3210, -5670), (3690,
    -4509, 5862), (-5370, -6138, -1341)), 0, 6, 14,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0217 : BasePool := (.node gPool6p14_pool14_part_0215
    gPool6p14_pool14_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0218 : BasePool := (.node gPool6p14_pool14_part_0214
    gPool6p14_pool14_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0219 : BasePool := (.node gPool6p14_pool14_part_0211
    gPool6p14_pool14_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0220 : BasePool := (.node gPool6p14_pool14_part_0204
    gPool6p14_pool14_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0221 : BasePool := (.leaf ⟨((7395, -2286, 2898), (-2610,
    -7827, 486), (2610,
    -1350, -7725)), 0, 6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0222 : BasePool := (.leaf ⟨((7945, 1960, 1160), (-872,
    -1271, 8120), (2104, -7928,
    -1015)), 2, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0223 : BasePool := (.node gPool6p14_pool14_part_0221
    gPool6p14_pool14_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0224 : BasePool := (.leaf ⟨((-6905, -4340, 1340), (3052,
    -6239, -4480), (3364,
    -3248, 6815)), 2, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0225 : BasePool := (.leaf ⟨((5945, -5740, -140), (-812,
    -641, -8200), (5684, 5912,
    -1025)), 2, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0226 : BasePool := (.node gPool6p14_pool14_part_0224
    gPool6p14_pool14_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0227 : BasePool := (.node gPool6p14_pool14_part_0223
    gPool6p14_pool14_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0228 : BasePool := (.leaf ⟨((4255, 4540, -5440), (932,
    -6649, -4820),
    (-7024, 1868, -3935)), 2, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0229 : BasePool := (.leaf ⟨((-4103, 6796, 2300), (-5996,
    -4703, 3200),
    (3940, -80, 7265)), 2, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0230 : BasePool := (.node gPool6p14_pool14_part_0228
    gPool6p14_pool14_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0231 : BasePool := (.leaf ⟨((-4031, 892, 7160), (580,
    -8135,
    1340),
    (7192, 1156, 3905)), 2, 1, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0232 : BasePool := (.leaf ⟨((2495, -6040, -5060), (-232,
    5249, -6380), (7876,
    2068, 1415)), 2, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0233 : BasePool := (.node gPool6p14_pool14_part_0231
    gPool6p14_pool14_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0234 : BasePool := (.node gPool6p14_pool14_part_0230
    gPool6p14_pool14_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0235 : BasePool := (.node gPool6p14_pool14_part_0227
    gPool6p14_pool14_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0236 : BasePool := (.leaf ⟨((-7745, -2360, -1660), (-232,
    5249, -6380), (2876, -5932, -4985)), 2, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0237 : BasePool := (.leaf ⟨((4865, 3020, -5960), (6452,
    -4039,
    3220), (-1736, -6548, -4735)), 2, 1, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0238 : BasePool := (.node gPool6p14_pool14_part_0236
    gPool6p14_pool14_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0239 : BasePool := (.leaf ⟨((-3713, 3016, 6740), (7384,
    1537, 3380), (-20, 7540, -3385)), 2, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0240 : BasePool := (.leaf ⟨((1289, -3448, -7400), (-4280,
    -6665,
    2360), (-6952, 3464, -2825)), 2, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0241 : BasePool := (.node gPool6p14_pool14_part_0239
    gPool6p14_pool14_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0242 : BasePool := (.node gPool6p14_pool14_part_0238
    gPool6p14_pool14_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0243 : BasePool := (.leaf ⟨((5417, 1856, -5960),
    (4544, -6583, 2080), (-4280, -4640, -5335)), 2, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0244 : BasePool := (.leaf ⟨((2057, -4024, -6920),
    (-7624, 1193, -2960), (2440, 7120, -3415)), 2, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0245 : BasePool := (.node gPool6p14_pool14_part_0243
    gPool6p14_pool14_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0246 : BasePool := (.leaf ⟨((-7295, -3860,
    440), (1172, -3079, -7580), (3704, -6628, 3265)), 2, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0247 : BasePool := (.leaf ⟨((4151, -5632,
    -4400), (-7040, -2345, -3640), (1232, 5576, -5975)), 2, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0248 : BasePool := (.node gPool6p14_pool14_part_0246
    gPool6p14_pool14_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0249 : BasePool := (.node gPool6p14_pool14_part_0245
    gPool6p14_pool14_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0250 : BasePool := (.node gPool6p14_pool14_part_0242
    gPool6p14_pool14_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0251 : BasePool := (.node gPool6p14_pool14_part_0235
    gPool6p14_pool14_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0252 : BasePool := (.node gPool6p14_pool14_part_0220
    gPool6p14_pool14_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0253 : BasePool := (.node gPool6p14_pool14_part_0189
    gPool6p14_pool14_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0254 : BasePool := (.node gPool6p14_pool14_part_0126
    gPool6p14_pool14_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0255 : BasePool := (.leaf ⟨((4865, -5080, -4340), (5288,
    6209, -1340), (4084,
    -1988, 6905)), 2, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0256 : BasePool := (.leaf ⟨((6905, -2260, 3940), (-2612,
    -7841, 80), (3716, -1312,
    -7265)), 2, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0257 : BasePool := (.node gPool6p14_pool14_part_0255
    gPool6p14_pool14_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0258 : BasePool := (.leaf ⟨((-1537, -3016, 7540), (3016,
    6913, 3380), (-7540,
    3380, -185)), 2, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0259 : BasePool := (.leaf ⟨((-6815, 580, 4640), (4388,
    -2041, 6700), (1616, 7988,
    1375)), 2, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0260 : BasePool := (.node gPool6p14_pool14_part_0258
    gPool6p14_pool14_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0261 : BasePool := (.node gPool6p14_pool14_part_0257
    gPool6p14_pool14_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0262 : BasePool := (.leaf ⟨((1705, -7160, -3760), (-8072,
    -1271, -1240),
    (496, 3928, -7255)), 2, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0263 : BasePool := (.leaf ⟨((-5335, 4640, -4280), (-6304,
    -3625, 3928), (328,
    5800, 5879)), 2, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0264 : BasePool := (.node gPool6p14_pool14_part_0262
    gPool6p14_pool14_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0265 : BasePool := (.leaf ⟨((-5879, -5480, 1928), (5272,
    -6185, -1504), (2440,
    160, 7895)), 2, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0266 : BasePool := (.leaf ⟨((7777, 2320, -1564), (-1120,
    6815, 4540), (2564, -4060,
    6727)), 2, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0267 : BasePool := (.node gPool6p14_pool14_part_0265
    gPool6p14_pool14_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0268 : BasePool := (.node gPool6p14_pool14_part_0264
    gPool6p14_pool14_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0269 : BasePool := (.node gPool6p14_pool14_part_0261
    gPool6p14_pool14_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0270 : BasePool := (.leaf ⟨((-6569, -4400, 2408), (5008,
    -5975,
    2744), (280, 3640, 7415)), 2, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0271 : BasePool := (.leaf ⟨((5879, -2440, 5272), (1928,
    7895, 1504),
    (-5480, 160, 6185)), 2, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0272 : BasePool := (.node gPool6p14_pool14_part_0270
    gPool6p14_pool14_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0273 : BasePool := (.leaf ⟨((-7295, 2260, -3160), (-1964,
    3655, 7148),
    (3352, 7060, -2689)), 2, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0274 : BasePool := (.leaf ⟨((-7175, -140, 4100), (4084,
    -1025, 7112), (388,
    8200, 959)), 2, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0275 : BasePool := (.node gPool6p14_pool14_part_0273
    gPool6p14_pool14_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0276 : BasePool := (.node gPool6p14_pool14_part_0272
    gPool6p14_pool14_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0277 : BasePool := (.leaf ⟨((7937, -1420, 1816), (1460,
    8135, -20),
    (-1784, 340, 8063)), 2, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0278 : BasePool := (.leaf ⟨((-3103, -4060, 6496), (-1540,
    -6535, -4820),
    (7504, -3020, 1697)), 2, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0279 : BasePool := (.node gPool6p14_pool14_part_0277
    gPool6p14_pool14_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0280 : BasePool := (.leaf ⟨((5281, 6100, -1792), (5708,
    -5575,
    -2156), (-2800, 140, -7775)), 2, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0281 : BasePool := (.leaf ⟨((7895, -2440, 160), (904,
    3415,
    7472),
    (-2272, -7120, 3529)), 2, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0282 : BasePool := (.node gPool6p14_pool14_part_0280
    gPool6p14_pool14_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0283 : BasePool := (.node gPool6p14_pool14_part_0279
    gPool6p14_pool14_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0284 : BasePool := (.node gPool6p14_pool14_part_0276
    gPool6p14_pool14_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0285 : BasePool := (.node gPool6p14_pool14_part_0269
    gPool6p14_pool14_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0286 : BasePool := (.leaf ⟨((-7801, -1420,
    2332), (2668, -2465, 7424), (-580, 7760, 2785)), 2, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0287 : BasePool := (.leaf ⟨((5945, -4060, 4060),
    (3556, -1985, -7192), (4508, 6920, 319)), 2, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0288 : BasePool := (.node gPool6p14_pool14_part_0286
    gPool6p14_pool14_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0289 : BasePool := (.leaf ⟨((5855, -3760, -4460),
    (-5216, -545, -6388), (2612, 7340, -2759)), 2, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0290 : BasePool := (.leaf ⟨((7337, -3760, -584),
    (-2320, -3415, -7160), (3016, 6520, -4087)), 2, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0291 : BasePool := (.node gPool6p14_pool14_part_0289
    gPool6p14_pool14_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0292 : BasePool := (.node gPool6p14_pool14_part_0288
    gPool6p14_pool14_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0293 : BasePool := (.leaf ⟨((4729,
    3100, -6028), (6628, -575, 4904), (1420, -7640, -2815)), 2, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0294 : BasePool := (.leaf ⟨((4729, 1420,
    -6628), (-6028, -2815, -4904), (-3100, 7640, -575)), 2, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0295 : BasePool := (.node gPool6p14_pool14_part_0293
    gPool6p14_pool14_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0296 : BasePool := (.leaf ⟨((1705,
    -7160, -3760), (-1784, 3415, -7312), (7888, 2320, -841)), 2, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0297 : BasePool := (.leaf ⟨((7225, -3860,
    1100), (-116, -2465, -7888), (4012, 6880, -2209)), 2, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0298 : BasePool := (.node gPool6p14_pool14_part_0296
    gPool6p14_pool14_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0299 : BasePool := (.node gPool6p14_pool14_part_0295
    gPool6p14_pool14_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0300 : BasePool := (.node gPool6p14_pool14_part_0292
    gPool6p14_pool14_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0301 : BasePool := (.leaf ⟨((6847, 2500, 3896), (4540,
    -4985, -4780), (904, 6100, -5503)), 2, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0302 : BasePool := (.leaf ⟨((6559, -1820, 4688), (4988,
    3335, -5684), (-640, 7340, 3745)), 2, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0303 : BasePool := (.node gPool6p14_pool14_part_0301
    gPool6p14_pool14_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0304 : BasePool := (.leaf ⟨((4985, -1660, -6380), (-2876,
    -7745, -232), (-5932, 2360, -5249)), 2, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0305 : BasePool := (.leaf ⟨((-4897, 6380, -1904), (-1460,
    -3335, -7420), (-6496, -4060, 3103)), 2, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0306 : BasePool := (.node gPool6p14_pool14_part_0304
    gPool6p14_pool14_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0307 : BasePool := (.node gPool6p14_pool14_part_0303
    gPool6p14_pool14_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0308 : BasePool := (.leaf ⟨((-1247, -1100, 8096), (-6380,
    -4985, -1660), (5104, -6500, -97)), 2, 3, 9,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0309 : BasePool := (.leaf ⟨((7687, 1420, 2684), (-3020,
    2815, 7160), (316, -7640, 3137)), 2, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0310 : BasePool := (.node gPool6p14_pool14_part_0308
    gPool6p14_pool14_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0311 : BasePool := (.leaf ⟨((-7511, -3440, 248), (-3248,
    7255, 2264), (-1160, 1960, -7945)), 2, 3, 11,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0312 : BasePool := (.leaf ⟨((-6943, 3440, -2876), (1760,
    -2785, -7580), (-4124, -6980, 1607)), 2, 3, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0313 : BasePool := (.node gPool6p14_pool14_part_0311
    gPool6p14_pool14_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0314 : BasePool := (.node gPool6p14_pool14_part_0310
    gPool6p14_pool14_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0315 : BasePool := (.node gPool6p14_pool14_part_0307
    gPool6p14_pool14_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0316 : BasePool := (.node gPool6p14_pool14_part_0300
    gPool6p14_pool14_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0317 : BasePool := (.node gPool6p14_pool14_part_0285
    gPool6p14_pool14_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0318 : BasePool := (.leaf ⟨((-6047, 3760, 4196), (-4640,
    -6815,
    -580), (3196, -2780, 7097)), 2, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0319 : BasePool := (.leaf ⟨((-1823, 3280, 7364), (640,
    7585,
    -3220),
    (-8036, -140, -1927)), 2, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0320 : BasePool := (.node gPool6p14_pool14_part_0318
    gPool6p14_pool14_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0321 : BasePool := (.leaf ⟨((-6815, -4640, -580), (4304,
    -6625,
    2428), (-1828, 1700, 7879)), 2, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0322 : BasePool := (.leaf ⟨((6335, 1160, -5180), (1816,
    7105, 3812),
    (4988, -4060, 5191)), 2, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0323 : BasePool := (.node gPool6p14_pool14_part_0321
    gPool6p14_pool14_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0324 : BasePool := (.node gPool6p14_pool14_part_0320
    gPool6p14_pool14_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0325 : BasePool := (.leaf ⟨((-3335, 4060, 6380), (-7556,
    -1505, -2992), (-308, -7040, 4319)), 2, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0326 : BasePool := (.leaf ⟨((2345, -7840, -1160), (7136,
    2615, -3248), (3448, -80, 7511)), 2, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0327 : BasePool := (.node gPool6p14_pool14_part_0325
    gPool6p14_pool14_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0328 : BasePool := (.leaf ⟨((5761, -4820, -3448), (3052,
    6535, -4036), (5080, 1540, 6335)), 2, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0329 : BasePool := (.leaf ⟨((8135, 1124, -932), (-860,
    -575,
    -8200), (-1180, 8168, -449)), 2, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0330 : BasePool := (.node gPool6p14_pool14_part_0328
    gPool6p14_pool14_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0331 : BasePool := (.node gPool6p14_pool14_part_0327
    gPool6p14_pool14_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0332 : BasePool := (.node gPool6p14_pool14_part_0324
    gPool6p14_pool14_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0333 : BasePool := (.leaf ⟨((3455, -7468,
    -776), (2260, 1849, -7732), (7160, 3020, 2815)), 2, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0334 : BasePool := (.leaf ⟨((-2785, -160, 7780),
    (-7760, 673, -2764), (-580, -8236, -377)), 2, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0335 : BasePool := (.node gPool6p14_pool14_part_0333
    gPool6p14_pool14_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0336 : BasePool := (.leaf ⟨((-5215, 5120, -3860),
    (-4720, -6433, -2156), (-4340, 844, 6983)), 2, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0337 : BasePool := (.leaf ⟨((-6335, 4036, -3448),
    (-1540, -6535, -4820), (-5080, -3052, 5761)), 2, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0338 : BasePool := (.node gPool6p14_pool14_part_0336
    gPool6p14_pool14_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0339 : BasePool := (.node gPool6p14_pool14_part_0335
    gPool6p14_pool14_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0340 : BasePool := (.leaf ⟨((7585,
    1516, 2912), (140, 7175, -4100), (-3280, 3812, 6559)), 2, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0341 : BasePool := (.leaf ⟨((-5545, 4208,
    4456), (3760, 7081, -2008), (-4840, 680, -6665)), 2, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0342 : BasePool := (.node gPool6p14_pool14_part_0340
    gPool6p14_pool14_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0343 : BasePool := (.leaf ⟨((-6215,
    -2540, 4820), (5260, -4703, 4304), (1420, 6304, 5153)), 2, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0344 : BasePool := (.leaf ⟨((3335, -676,
    -7532), (4060, 7105, 1160), (6380, -4168, 3199)), 2, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0345 : BasePool := (.node gPool6p14_pool14_part_0343
    gPool6p14_pool14_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0346 : BasePool := (.node gPool6p14_pool14_part_0342
    gPool6p14_pool14_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0347 : BasePool := (.node gPool6p14_pool14_part_0339
    gPool6p14_pool14_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0348 : BasePool := (.node gPool6p14_pool14_part_0332
    gPool6p14_pool14_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0349 : BasePool := (.leaf ⟨((6535, 3052, -4036), (-4820,
    5761, -3448), (1540, 5080, 6335)), 2, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0350 : BasePool := (.leaf ⟨((-3455, 6952, -2836), (-7160,
    -2111, 3548), (2260, 3940, 6905)), 2, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0351 : BasePool := (.node gPool6p14_pool14_part_0349
    gPool6p14_pool14_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0352 : BasePool := (.leaf ⟨((-1735, 1700, 7900), (7900,
    -1343, 2024), (1700, 7976, -1343)), 2, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0353 : BasePool := (.leaf ⟨((-2785, 6980, -3440), (-7580,
    -1607, 2876), (1760, 4124, 6943)), 2, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0354 : BasePool := (.node gPool6p14_pool14_part_0352
    gPool6p14_pool14_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0355 : BasePool := (.node gPool6p14_pool14_part_0351
    gPool6p14_pool14_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0356 : BasePool := (.leaf ⟨((4985, -6100, 2500), (4780,
    5503, 3896), (-4540, -904, 6847)), 2, 6,
    18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0357 : BasePool := (.leaf ⟨((-1495, 104, 8128), (6040,
    5545,
    1040), (-5440, 6128, -1079)), 2, 6, 19,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0358 : BasePool := (.node gPool6p14_pool14_part_0356
    gPool6p14_pool14_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0359 : BasePool := (.leaf ⟨((8105, 368, 1576), (-1040,
    7351,
    3632), (-1240, -3760, 7255)), 2, 6, 19,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0360 : BasePool := (.leaf ⟨((-6335, 5080, -1540), (-4840,
    -4543, 4924), (2180, 4676, 6457)), 2, 6, 19,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0361 : BasePool := (.node gPool6p14_pool14_part_0359
    gPool6p14_pool14_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0362 : BasePool := (.node gPool6p14_pool14_part_0358
    gPool6p14_pool14_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0363 : BasePool := (.node gPool6p14_pool14_part_0355
    gPool6p14_pool14_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0364 : BasePool := (.leaf ⟨((-4417, 3544, 6020), (6856,
    833,
    4540), (1340, 7420,
    -3385)), 3, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0365 : BasePool := (.leaf ⟨((3871, -5572, 4720), (6940,
    1145, -4340), (2272, 5996, 5215)),
    3, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0366 : BasePool := (.node gPool6p14_pool14_part_0364
    gPool6p14_pool14_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0367 : BasePool := (.leaf ⟨((-3335, -580, 7540), (6812,
    -3809, 2720), (3284, 7312, 2015)),
    3, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0368 : BasePool := (.leaf ⟨((3079, 1172, -7580), (-3860,
    7295, -440), (6628, 3704, 3265)), 3, 1, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0369 : BasePool := (.node gPool6p14_pool14_part_0367
    gPool6p14_pool14_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0370 : BasePool := (.node gPool6p14_pool14_part_0366
    gPool6p14_pool14_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0371 : BasePool := (.leaf ⟨((3199, -4168, -6380), (1160,
    7105, -4060), (7532, 676, 3335)),
    3, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0372 : BasePool := (.leaf ⟨((4417, -2044, -6680), (3644,
    7417, 140), (5960, -3020, 4865)), 3, 1, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0373 : BasePool := (.node gPool6p14_pool14_part_0371
    gPool6p14_pool14_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0374 : BasePool := (.leaf ⟨((-4105, -440, 7160), (7048,
    1289, 4120), (-1336, 8152, -265)), 3, 1, 9,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0375 : BasePool := (.leaf ⟨((-6313, -4784, 2360), (-3184,
    6313, 4280), (-4280, 2360, -6665)), 3, 1, 9,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0376 : BasePool := (.node gPool6p14_pool14_part_0374
    gPool6p14_pool14_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0377 : BasePool := (.node gPool6p14_pool14_part_0373
    gPool6p14_pool14_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0378 : BasePool := (.node gPool6p14_pool14_part_0370
    gPool6p14_pool14_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0379 : BasePool := (.node gPool6p14_pool14_part_0363
    gPool6p14_pool14_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0380 : BasePool := (.node gPool6p14_pool14_part_0348
    gPool6p14_pool14_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0381 : BasePool := (.node gPool6p14_pool14_part_0317
    gPool6p14_pool14_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0382 : BasePool := (.leaf ⟨((-3641, 7412, 340), (-340,
    -545,
    8240), (7412, 3616, 545)), 3, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0383 : BasePool := (.leaf ⟨((-1849, 7468, 3020), (-2260,
    -3455, 7160),
    (7732, 776, 2815)), 3, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0384 : BasePool := (.node gPool6p14_pool14_part_0382
    gPool6p14_pool14_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0385 : BasePool := (.leaf ⟨((-7105, -3740, -1960),
    (-1508,
    5831,
    -5660), (3944, -4508, -5695)), 3, 1, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0386 : BasePool := (.leaf ⟨((5417, -4544, 4280), (-1856,
    -6583,
    -4640), (5960, 2080, -5335)), 3, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0387 : BasePool := (.node gPool6p14_pool14_part_0385
    gPool6p14_pool14_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0388 : BasePool := (.node gPool6p14_pool14_part_0384
    gPool6p14_pool14_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0389 : BasePool := (.leaf ⟨((-4553, 6896, 160),
    (5104, 3497, -5480), (-4640, -2920, -6185)), 3, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0390 : BasePool := (.leaf ⟨((-6457, -4676, 2180),
    (4924, -4543, 4840), (-1540, 5080, 6335)), 3, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0391 : BasePool := (.node gPool6p14_pool14_part_0389
    gPool6p14_pool14_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0392 : BasePool := (.leaf ⟨((-6943, -4124,
    1760), (2876, -1607, 7580), (-3440, 6980, 2785)), 3, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0393 : BasePool := (.leaf ⟨((-4295, 140, 7060),
    (7052, 511, 4280), (-364, 8248, -385)), 3, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0394 : BasePool := (.node gPool6p14_pool14_part_0392
    gPool6p14_pool14_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0395 : BasePool := (.node gPool6p14_pool14_part_0391
    gPool6p14_pool14_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0396 : BasePool := (.node gPool6p14_pool14_part_0388
    gPool6p14_pool14_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0397 : BasePool := (.leaf ⟨((3647,
    -7004, -2440), (-5404, -647, -6220), (5080, 4340, -4865)), 3, 1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0398 : BasePool := (.leaf ⟨((-7969,
    -2192, 20), (-2080, 7585, 2540), (-692, 2444, -7865)), 3, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0399 : BasePool := (.node gPool6p14_pool14_part_0397
    gPool6p14_pool14_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0400 : BasePool := (.leaf ⟨((-6647,
    4904, 280), (-4504, -5897, -3640), (-1960, -3080, 7415)), 3, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0401 : BasePool := (.leaf ⟨((6719, 1000,
    -4708), (-4808, 1025, -6644), (-220, 8140, 1415)), 3, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0402 : BasePool := (.node gPool6p14_pool14_part_0400
    gPool6p14_pool14_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0403 : BasePool := (.node gPool6p14_pool14_part_0399
    gPool6p14_pool14_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0404 : BasePool := (.leaf ⟨((-6433, 4720, 2156), (-5120,
    -5215, -3860), (-844, -4340, 6983)), 3, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0405 : BasePool := (.leaf ⟨((5249, 5800, -2668), (-4232,
    575, -7076), (-4780, 5860, 3335)), 3, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0406 : BasePool := (.node gPool6p14_pool14_part_0404
    gPool6p14_pool14_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0407 : BasePool := (.leaf ⟨((7175, -140, 4100), (-1516,
    7585, 2912), (-3812, -3280, 6559)), 3, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0408 : BasePool := (.leaf ⟨((-841, 7120, 4112), (7888,
    1865,
    -1616), (-2320, 3760, -6985)), 3, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0409 : BasePool := (.node gPool6p14_pool14_part_0407
    gPool6p14_pool14_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0410 : BasePool := (.node gPool6p14_pool14_part_0406
    gPool6p14_pool14_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0411 : BasePool := (.node gPool6p14_pool14_part_0403
    gPool6p14_pool14_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0412 : BasePool := (.node gPool6p14_pool14_part_0396
    gPool6p14_pool14_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0413 : BasePool := (.leaf ⟨((8057, 1780, 476), (-1460,
    4865,
    6520), (1124, -6440, 5057)), 3,
    2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0414 : BasePool := (.leaf ⟨((-3385, 4540, 6020), (-3364,
    -6815, 3248), (6748, -1120, 4639)), 3, 2, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0415 : BasePool := (.node gPool6p14_pool14_part_0413
    gPool6p14_pool14_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0416 : BasePool := (.leaf ⟨((-7967, -1180, -1856),
    (-1340,
    8135, 580), (1744, 860, -8033)), 3, 2, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0417 : BasePool := (.leaf ⟨((-6985, -2960, -3280),
    (-4336,
    3415, 6152), (-848, 6920, -4439)), 3, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0418 : BasePool := (.node gPool6p14_pool14_part_0416
    gPool6p14_pool14_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0419 : BasePool := (.node gPool6p14_pool14_part_0415
    gPool6p14_pool14_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0420 : BasePool := (.leaf ⟨((-5887, -1160, 5684), (4120,
    4865, 5260), (-4084, 6580, -2887)), 3, 2,
    5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0421 : BasePool := (.leaf ⟨((4417, -5380, 4456), (4100,
    6265, 3500), (-5656, 340, 6017)), 3, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0422 : BasePool := (.node gPool6p14_pool14_part_0420
    gPool6p14_pool14_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0423 : BasePool := (.leaf ⟨((-3335, 1460, 7420), (5684,
    -4865, 3512), (4988, 6520, 959)), 3, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0424 : BasePool := (.leaf ⟨((3839, -6860, 2552), (7052,
    2695, -3364), (1960, 3740, 7105)), 3, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0425 : BasePool := (.node gPool6p14_pool14_part_0423
    gPool6p14_pool14_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0426 : BasePool := (.node gPool6p14_pool14_part_0422
    gPool6p14_pool14_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0427 : BasePool := (.node gPool6p14_pool14_part_0419
    gPool6p14_pool14_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0428 : BasePool := (.leaf ⟨((-3265, -440, 7580), (-3704,
    7295, -1172), (-6628, -3860, -3079)), 3,
    2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0429 : BasePool := (.leaf ⟨((8159, -1040, 812), (-1312,
    -5855, 5684), (-140, -5740, -5945)), 3, 2, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0430 : BasePool := (.node gPool6p14_pool14_part_0428
    gPool6p14_pool14_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0431 : BasePool := (.leaf ⟨((5879, 5800, -328), (3928,
    -3625, 6304), (4280, -4640, -5335)), 3, 2, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0432 : BasePool := (.leaf ⟨((-3745, 640, 7340), (-4144,
    6625, -2692), (-6092, -4900, -2681)), 3, 2, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0433 : BasePool := (.node gPool6p14_pool14_part_0431
    gPool6p14_pool14_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0434 : BasePool := (.node gPool6p14_pool14_part_0430
    gPool6p14_pool14_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0435 : BasePool := (.leaf ⟨((-505, 6940, 4460), (-5956,
    2785, -5008), (-5708, -3520, 4831)),
    3, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0436 : BasePool := (.leaf ⟨((-4985, 5660, -3380), (764,
    4705, 6752), (6548, 3760, -3361)), 3, 2,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0437 : BasePool := (.node gPool6p14_pool14_part_0435
    gPool6p14_pool14_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0438 : BasePool := (.leaf ⟨((-6215, 2540, -4820), (-2836,
    4735, 6152), (4652, 6280, -2689)), 3,
    2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0439 : BasePool := (.leaf ⟨((7753, 2720, -896), (2720,
    -6185, 4760), (896, -4760, -6697)), 3, 2, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0440 : BasePool := (.node gPool6p14_pool14_part_0438
    gPool6p14_pool14_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0441 : BasePool := (.node gPool6p14_pool14_part_0437
    gPool6p14_pool14_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0442 : BasePool := (.node gPool6p14_pool14_part_0434
    gPool6p14_pool14_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0443 : BasePool := (.node gPool6p14_pool14_part_0427
    gPool6p14_pool14_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0444 : BasePool := (.node gPool6p14_pool14_part_0412
    gPool6p14_pool14_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0445 : BasePool := (.leaf ⟨((-5191, -5180, 3812), (-4988,
    6335,
    1816), (-4060, -1160, -7105)), 3, 2, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0446 : BasePool := (.leaf ⟨((6335, -3140, 4280), (-2564,
    4025,
    6748), (-4648, -6500, 2111)), 3, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0447 : BasePool := (.node gPool6p14_pool14_part_0445
    gPool6p14_pool14_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0448 : BasePool := (.leaf ⟨((1495, -4960, -6440), (-8096,
    -1495, -728), (-728, 6440, -5129)), 3, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0449 : BasePool := (.leaf ⟨((-3335, 5060, 5620), (7076,
    4255,
    368), (-2668, 4960, -6049)), 3, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0450 : BasePool := (.node gPool6p14_pool14_part_0448
    gPool6p14_pool14_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0451 : BasePool := (.node gPool6p14_pool14_part_0447
    gPool6p14_pool14_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0452 : BasePool := (.leaf ⟨((6497, 220, -5104),
    (-5060, 1415, -6380), (704, 8140, 1247)), 3, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0453 : BasePool := (.leaf ⟨((-6905, -3940, 2260), (3716,
    -7265, -1312), (2612, -80, 7841)), 3, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0454 : BasePool := (.node gPool6p14_pool14_part_0452
    gPool6p14_pool14_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0455 : BasePool := (.leaf ⟨((7351, 1040, -3632), (-368,
    8105, 1576), (3760, -1240, 7255)), 3, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0456 : BasePool := (.leaf ⟨((-6815, 2960, -3620), (-1856,
    -7585,
    -2708), (-4292, -1420, 6919)), 3, 2, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0457 : BasePool := (.node gPool6p14_pool14_part_0455
    gPool6p14_pool14_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0458 : BasePool := (.node gPool6p14_pool14_part_0454
    gPool6p14_pool14_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0459 : BasePool := (.node gPool6p14_pool14_part_0451
    gPool6p14_pool14_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0460 : BasePool := (.leaf ⟨((-3169, 7420,
    -1792), (4508, 3385, 6044), (6160, 1340, -5345)), 3, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0461 : BasePool := (.leaf ⟨((7687, 3020, 316),
    (1420, -2815, -7640), (-2684, 7160, -3137)), 3, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0462 : BasePool := (.node gPool6p14_pool14_part_0460
    gPool6p14_pool14_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0463 : BasePool := (.leaf ⟨((3265, -6940,
    -3080), (4196, -1145, 7028), (-6328, -4340, 3071)), 3, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0464 : BasePool := (.leaf ⟨((3625, -640,
    -7400), (7424, 55, 3632), (-232, -8240, 599)), 3, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0465 : BasePool := (.node gPool6p14_pool14_part_0463
    gPool6p14_pool14_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0466 : BasePool := (.node gPool6p14_pool14_part_0462
    gPool6p14_pool14_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0467 : BasePool := (.leaf ⟨((6185,
    -4640, -2920), (-5216, -3625, -5288), (1688, 5800, -5641)), 3, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0468 : BasePool := (.leaf ⟨((-3935,
    1460, 7120), (-724, -8135, 1268), (7232, -20, 4001)), 3, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0469 : BasePool := (.node gPool6p14_pool14_part_0467
    gPool6p14_pool14_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0470 : BasePool := (.leaf ⟨((-6815,
    -4060, 2320), (-4676, 5945, -3332), (-32, -4060, -7199)), 3, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0471 : BasePool := (.leaf ⟨((5249, -4460,
    4568), (-2668, -6905, -3676), (5800, 860, -5825)), 3, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0472 : BasePool := (.node gPool6p14_pool14_part_0470
    gPool6p14_pool14_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0473 : BasePool := (.node gPool6p14_pool14_part_0469
    gPool6p14_pool14_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0474 : BasePool := (.node gPool6p14_pool14_part_0466
    gPool6p14_pool14_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0475 : BasePool := (.node gPool6p14_pool14_part_0459
    gPool6p14_pool14_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0476 : BasePool := (.leaf ⟨((-2465, 7760, 1420), (-7424,
    -2785, 2332), (2668, -580, 7801)), 3, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0477 : BasePool := (.leaf ⟨((6649, 4820, -932), (-1868,
    3935, 7024), (4540, -5440, 4255)), 3, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0478 : BasePool := (.node gPool6p14_pool14_part_0476
    gPool6p14_pool14_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0479 : BasePool := (.leaf ⟨((-5033, -5080, 4144), (5800,
    -1015, 5800), (-3056, 6440, 4183)), 3, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0480 : BasePool := (.leaf ⟨((-7255, -3440, -1960),
    (-1264,
    -1865, 7952), (-3752, 7280, 1111)), 3, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0481 : BasePool := (.node gPool6p14_pool14_part_0479
    gPool6p14_pool14_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0482 : BasePool := (.node gPool6p14_pool14_part_0478
    gPool6p14_pool14_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0483 : BasePool := (.leaf ⟨((-6817, -1040, 4556), (4640,
    -2465, 6380), (556, 7820, 2617)), 3, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0484 : BasePool := (.leaf ⟨((-3809, -580, 7312), (6812,
    -3335, 3284), (2720, 7540, 2015)), 3, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0485 : BasePool := (.node gPool6p14_pool14_part_0483
    gPool6p14_pool14_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0486 : BasePool := (.leaf ⟨((-5345, 5060, 3760), (-4124,
    -6535, 2932), (4768, 20, 6751)), 3, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0487 : BasePool := (.leaf ⟨((6625, -640, 4900), (-4144,
    3745, 6092), (-2692, -7340, 2681)), 3, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0488 : BasePool := (.node gPool6p14_pool14_part_0486
    gPool6p14_pool14_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0489 : BasePool := (.node gPool6p14_pool14_part_0485
    gPool6p14_pool14_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0490 : BasePool := (.node gPool6p14_pool14_part_0482
    gPool6p14_pool14_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0491 : BasePool := (.leaf ⟨((4553, 2800, -6304), (2320,
    -7735, -1760), (-6496, -800, -5047)), 3, 3,
    7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0492 : BasePool := (.leaf ⟨((5887, -4120, 4084), (-1160,
    4865, 6580), (-5684, -5260, 2887)), 3, 3, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0493 : BasePool := (.node gPool6p14_pool14_part_0491
    gPool6p14_pool14_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0494 : BasePool := (.leaf ⟨((-5575, 5860, 1700), (4964,
    5695, -3352), (-3548, -1240, -7361)), 3, 3,
    8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0495 : BasePool := (.leaf ⟨((4159, -6040, -3812), (-1688,
    3455, -7316), (6940, 4460, 505)), 3, 3, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0496 : BasePool := (.node gPool6p14_pool14_part_0494
    gPool6p14_pool14_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0497 : BasePool := (.node gPool6p14_pool14_part_0493
    gPool6p14_pool14_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0498 : BasePool := (.leaf ⟨((4831, -3520, -5708), (-5008,
    2785, -5956), (4460, 6940, -505)),
    3, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0499 : BasePool := (.leaf ⟨((-7489, 580, -3448), (-2948,
    3335, 6964), (1880, 7540, -2815)), 3, 3,
    9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0500 : BasePool := (.node gPool6p14_pool14_part_0498
    gPool6p14_pool14_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0501 : BasePool := (.leaf ⟨((5945, 4060, -4060), (-4676,
    6815, -32), (3332, 2320, 7199)), 3, 3,
    10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0502 : BasePool := (.leaf ⟨((449, 1180, 8168), (932,
    -8135,
    1124), (8200, 860, -575)), 3, 3, 11,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0503 : BasePool := (.node gPool6p14_pool14_part_0501
    gPool6p14_pool14_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0504 : BasePool := (.node gPool6p14_pool14_part_0500
    gPool6p14_pool14_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0505 : BasePool := (.node gPool6p14_pool14_part_0497
    gPool6p14_pool14_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0506 : BasePool := (.node gPool6p14_pool14_part_0490
    gPool6p14_pool14_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0507 : BasePool := (.node gPool6p14_pool14_part_0475
    gPool6p14_pool14_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0508 : BasePool := (.node gPool6p14_pool14_part_0444
    gPool6p14_pool14_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0509 : BasePool := (.node gPool6p14_pool14_part_0381
    gPool6p14_pool14_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p14_pool14_part_0510 : BasePool := (.node gPool6p14_pool14_part_0254
    gPool6p14_pool14_part_0509)

/-- Generated certificate root. -/
noncomputable def pool14 : BasePool := gPool6p14_pool14_part_0510

theorem pool14_ok : poolValid 19 29 dirs19 dirs29 pool14 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
