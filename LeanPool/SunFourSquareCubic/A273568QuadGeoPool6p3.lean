/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p3 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool3` for the quad geo pool6p3 case. -/
noncomputable abbrev gPool6p3_pool3_part_0000 : BasePool := (.leaf ⟨((6335, 5180, -1160), (1540,
    -65, 8120), (5080, -6440, -1015)), 2, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0001 : BasePool := (.leaf ⟨((-4025, -3140, 6500), (3860,
    -7225,
    -1100), (6100, 2500, 4985)), 2, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0002 : BasePool := (.node gPool6p3_pool3_part_0000
    gPool6p3_pool3_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0003 : BasePool := (.leaf ⟨((1735, -1700, -7900), (6100,
    5575, 140), (5300, -5860, 2425)), 2, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0004 : BasePool := (.leaf ⟨((-2815, -3020, 7160), (-5260,
    -4865,
    -4120), (5720, -5960, -265)), 3, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0005 : BasePool := (.node gPool6p3_pool3_part_0003
    gPool6p3_pool3_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0006 : BasePool := (.node gPool6p3_pool3_part_0002
    gPool6p3_pool3_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0007 : BasePool := (.leaf ⟨((-7105, -1160, -4060),
    (3640, 2345, -7040), (2140, -7840, -1505)), 3, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0008 : BasePool := (.leaf ⟨((3265, -6940, -3080),
    (-7580, -2785, -1760), (440, 3520, -7465)), 3, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0009 : BasePool := (.node gPool6p3_pool3_part_0007
    gPool6p3_pool3_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0010 : BasePool := (.leaf ⟨((-2825, 7640,
    1400), (2360, -575, 7900), (7400, 3100, -1985)), 4, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0011 : BasePool := (.leaf ⟨((3335, 4060, -6380),
    (-5620, -3335, -5060), (-5060, 6380, 1415)), 4, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0012 : BasePool := (.node gPool6p3_pool3_part_0010
    gPool6p3_pool3_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0013 : BasePool := (.node gPool6p3_pool3_part_0009
    gPool6p3_pool3_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0014 : BasePool := (.node gPool6p3_pool3_part_0006
    gPool6p3_pool3_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0015 : BasePool := (.leaf ⟨((4535, -5120, -4640), (640,
    -5215,
    6380), (-6880, -3860, -2465)), 4, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0016 : BasePool := (.leaf ⟨((6815, 580, -4640), (-4540,
    2785,
    -6320), (1120, 7760, 2615)), 4, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0017 : BasePool := (.node gPool6p3_pool3_part_0015
    gPool6p3_pool3_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0018 : BasePool := (.leaf ⟨((-2135, 1880, 7760), (7640,
    2815,
    1420), (-2320, 7540, -2465)), 4, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0019 : BasePool := (.leaf ⟨((3265, -4900, -5800), (1700,
    6625,
    -4640), (7400, 640, 3625)), 4, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0020 : BasePool := (.node gPool6p3_pool3_part_0018
    gPool6p3_pool3_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0021 : BasePool := (.node gPool6p3_pool3_part_0017
    gPool6p3_pool3_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0022 : BasePool := (.leaf ⟨((-65, 6440, 5180), (8120, 1015,
    -1160), (-1540, 5080, -6335)), 4, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0023 : BasePool := (.leaf ⟨((7615, -3160, -580), (2920,
    6185,
    4640), (-1340, -4480, 6815)), 4, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0024 : BasePool := (.node gPool6p3_pool3_part_0022
    gPool6p3_pool3_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0025 : BasePool := (.leaf ⟨((5235, 1530, -6210), (5274,
    3507,
    5310), (3618, -7326, 1245)), 0, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0026 : BasePool := (.leaf ⟨((-7725,
    2250, -1890), (666, -3837, -7290), (-2862, -6966, 3405)), 0, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0027 : BasePool := (.node gPool6p3_pool3_part_0025
    gPool6p3_pool3_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0028 : BasePool := (.node gPool6p3_pool3_part_0024
    gPool6p3_pool3_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0029 : BasePool := (.node gPool6p3_pool3_part_0021
    gPool6p3_pool3_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0030 : BasePool := (.node gPool6p3_pool3_part_0014
    gPool6p3_pool3_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0031 : BasePool := (.leaf ⟨((-2205, 3210, 7290), (-234,
    -7587,
    3270), (7962, 666, 2115)), 0, 1, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0032 : BasePool := (.leaf ⟨((-2973, 7686, 630), (630, 915,
    -8190), (-7686, -2898, -915)), 0, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0033 : BasePool := (.node gPool6p3_pool3_part_0031
    gPool6p3_pool3_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0034 : BasePool := (.leaf ⟨((7347, 846, -3690), (990,
    -8205,
    90), (-3654, -522, -7395)), 0, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0035 : BasePool := (.leaf ⟨((-4365, -3270, 6210), (-6534,
    4563, -2190), (-2562, -6066, -4995)), 0, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0036 : BasePool := (.node gPool6p3_pool3_part_0034
    gPool6p3_pool3_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0037 : BasePool := (.node gPool6p3_pool3_part_0033
    gPool6p3_pool3_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0038 : BasePool := (.leaf ⟨((1725, -4950, -6390), (-4554,
    4803, -4950), (6678, 4554, -1725)), 0, 1,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0039 : BasePool := (.leaf ⟨((-5235, 270, -6390), (-5886,
    3027,
    4950), (2502, 7686, -1725)), 0, 1, 19,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0040 : BasePool := (.node gPool6p3_pool3_part_0038
    gPool6p3_pool3_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0041 : BasePool := (.leaf ⟨((6525, 4350, -2610), (1854,
    -6003,
    -5370), (-4722, 3654, -5715)), 0, 1,
    20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0042 : BasePool := (.leaf ⟨((819, -8130, -1242), (-4050,
    -1485, 7050), (-7158, -90, -4131)), 0, 3, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0043 : BasePool := (.node gPool6p3_pool3_part_0041
    gPool6p3_pool3_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0044 : BasePool := (.node gPool6p3_pool3_part_0040
    gPool6p3_pool3_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0045 : BasePool := (.node gPool6p3_pool3_part_0037
    gPool6p3_pool3_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0046 : BasePool := (.leaf ⟨((3837, 2250, -6966), (-666,
    -7725,
    -2862), (-7290, 1890,
    -3405)), 0, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0047 : BasePool := (.leaf ⟨((2349, -7482, 2610), (-6282,
    -99,
    5370), (-4830, -3510,
    -5715)), 0, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0048 : BasePool := (.node gPool6p3_pool3_part_0046
    gPool6p3_pool3_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0049 : BasePool := (.leaf ⟨((6525, -4950, -1110), (-5046,
    -6147, -2250), (522,
    2454, -7875)), 0, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0050 : BasePool := (.leaf ⟨((1341, -6138, -5370), (5862,
    4509,
    -3690), (5670, -3210,
    5085)), 0, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0051 : BasePool := (.node gPool6p3_pool3_part_0049
    gPool6p3_pool3_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0052 : BasePool := (.node gPool6p3_pool3_part_0048
    gPool6p3_pool3_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0053 : BasePool := (.leaf ⟨((2925, -7650, 1110), (-7314,
    -3123, -2250),
    (2502, -186, -7875)), 0, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0054 : BasePool := (.leaf ⟨((-1053, 354, 8190), (7650,
    -2925,
    1110), (2946,
    7722, 45)), 0, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0055 : BasePool := (.node gPool6p3_pool3_part_0053
    gPool6p3_pool3_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0056 : BasePool := (.leaf ⟨((-7827, 486, -2610), (-1350,
    -7725, 2610), (-2286,
    2898, 7395)), 0, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0057 : BasePool := (.leaf ⟨((-7965, 2190, 270), (-270,
    -1971,
    8022), (2190, 7722,
    1971)), 0, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0058 : BasePool := (.node gPool6p3_pool3_part_0056
    gPool6p3_pool3_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0059 : BasePool := (.node gPool6p3_pool3_part_0055
    gPool6p3_pool3_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0060 : BasePool := (.node gPool6p3_pool3_part_0052
    gPool6p3_pool3_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0061 : BasePool := (.node gPool6p3_pool3_part_0045
    gPool6p3_pool3_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0062 : BasePool := (.node gPool6p3_pool3_part_0030
    gPool6p3_pool3_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0063 : BasePool := (.leaf ⟨((6525, -4626, 2082),
    (4350, 3357, -6174), (2610, 5970, 5085)), 0, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0064 : BasePool := (.leaf ⟨((-6525, -3102, 4014), (2610,
    3555, 6990), (-4350, 6786, -1827)), 0, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0065 : BasePool := (.node gPool6p3_pool3_part_0063
    gPool6p3_pool3_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0066 : BasePool := (.leaf ⟨((-7395, 522, -3654), (-90,
    -8205, -990), (-3690, -846, 7347)), 0, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0067 : BasePool := (.leaf ⟨((-4995, -4614, 4698), (-4410,
    6723, 1914), (-4890, -1350, -6525)), 0, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0068 : BasePool := (.node gPool6p3_pool3_part_0066
    gPool6p3_pool3_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0069 : BasePool := (.node gPool6p3_pool3_part_0065
    gPool6p3_pool3_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0070 : BasePool := (.leaf ⟨((-5715, 5706,
    1758), (2730, 333, 7794), (5310, 5970, -2115)), 0, 5, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0071 : BasePool := (.leaf ⟨((-6525, -1854, 4722),
    (-4350, 6003, -3654), (-2610, -5370, -5715)), 0, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0072 : BasePool := (.node gPool6p3_pool3_part_0070
    gPool6p3_pool3_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0073 : BasePool := (.leaf ⟨((1725, -126,
    -8082), (-7650, 2643, -1674), (2610, 7830, 435)), 0, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0074 : BasePool := (.leaf ⟨((5715, 5370, -2610),
    (3510, -99, 7482), (4830, -6282, -2349)), 0, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0075 : BasePool := (.node gPool6p3_pool3_part_0073
    gPool6p3_pool3_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0076 : BasePool := (.node gPool6p3_pool3_part_0072
    gPool6p3_pool3_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0077 : BasePool := (.node gPool6p3_pool3_part_0069
    gPool6p3_pool3_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0078 : BasePool := (.leaf ⟨((-7875, 186, 2502), (-2250,
    3123,
    -7314), (-1110, -7650, -2925)), 0, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0079 : BasePool := (.leaf ⟨((-6045, 5382, 1674), (4410,
    6045,
    -3510), (-3510, -1674, -7293)), 0, 6, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0080 : BasePool := (.node gPool6p3_pool3_part_0078
    gPool6p3_pool3_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0081 : BasePool := (.leaf ⟨((-7395, -522, -3654), (90,
    -8205,
    990), (-3690, 846, 7347)), 0, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0082 : BasePool := (.leaf ⟨((7175, 3500, 2140), (4100,
    -6265,
    -3500), (140, 4100, -7175)), 2, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0083 : BasePool := (.node gPool6p3_pool3_part_0081
    gPool6p3_pool3_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0084 : BasePool := (.node gPool6p3_pool3_part_0080
    gPool6p3_pool3_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0085 : BasePool := (.leaf ⟨((7945, -1160, -1960), (-1960,
    -7105, -3740), (-1160, 4060, -7105)), 2, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0086 : BasePool := (.leaf ⟨((6185, -160, -5480), (5120,
    -2785,
    5860), (-1960, -7780, -1985)), 2, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0087 : BasePool := (.node gPool6p3_pool3_part_0085
    gPool6p3_pool3_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0088 : BasePool := (.leaf ⟨((4105, 440, -7160), (-3160,
    -7295,
    -2260), (-6440, 3860, -3455)), 3, 0, 9,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0089 : BasePool := (.leaf ⟨((3335, 4780, -5860), (4060,
    -6535,
    -3020), (-6380, -1660, -4985)), 3, 0, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0090 : BasePool := (.node gPool6p3_pool3_part_0088
    gPool6p3_pool3_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0091 : BasePool := (.node gPool6p3_pool3_part_0087
    gPool6p3_pool3_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0092 : BasePool := (.node gPool6p3_pool3_part_0084
    gPool6p3_pool3_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0093 : BasePool := (.node gPool6p3_pool3_part_0077
    gPool6p3_pool3_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0094 : BasePool := (.leaf ⟨((-3335, 5060, 5620), (-6380,
    1415,
    -5060),
    (-4060, -6380, 3335)), 3, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0095 : BasePool := (.leaf ⟨((-2015, 1760, 7820), (2720,
    7735,
    -1040),
    (-7540, 2320, -2465)), 4, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0096 : BasePool := (.node gPool6p3_pool3_part_0094
    gPool6p3_pool3_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0097 : BasePool := (.leaf ⟨((1735, 1700, -7900), (-6100,
    5575,
    -140), (5300, 5860, 2425)), 4, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0098 : BasePool := (.leaf ⟨((6185, 5440, -680), (2720,
    -3935,
    -6740),
    (-4760, 4820, -4735)), 4, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0099 : BasePool := (.node gPool6p3_pool3_part_0097
    gPool6p3_pool3_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0100 : BasePool := (.node gPool6p3_pool3_part_0096
    gPool6p3_pool3_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0101 : BasePool := (.leaf ⟨((-3789, 7098, 1890), (-3402,
    189, -7530), (-6510, -4230, 2835)), 0, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0102 : BasePool := (.leaf ⟨((1971, -7722, -2190), (-8022,
    -1971,
    -270), (-270, 2190, -7965)), 0, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0103 : BasePool := (.node gPool6p3_pool3_part_0101
    gPool6p3_pool3_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0104 : BasePool := (.leaf ⟨((6147, 5046, -2250), (4950,
    -6525,
    -1110), (-2454, -522, -7875)), 0, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0105 : BasePool := (.leaf ⟨((99, 6282, 5370), (7482, -2349,
    2610),
    (3510, 4830, -5715)), 0, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0106 : BasePool := (.node gPool6p3_pool3_part_0104
    gPool6p3_pool3_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0107 : BasePool := (.node gPool6p3_pool3_part_0103
    gPool6p3_pool3_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0108 : BasePool := (.node gPool6p3_pool3_part_0100
    gPool6p3_pool3_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0109 : BasePool := (.leaf ⟨((6237, 2466, 4830),
    (1650, -7875, 1890), (5166, -462, -6435)), 0, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0110 : BasePool := (.leaf ⟨((-6381, -1758, 4950),
    (-4158, -3069, -6450), (3210, -7470, 1485)), 0, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0111 : BasePool := (.node gPool6p3_pool3_part_0109
    gPool6p3_pool3_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0112 : BasePool := (.leaf ⟨((-2211, 7902,
    990), (5202, 2211, -6030), (-6030, -990, -5565)), 0, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0113 : BasePool := (.leaf ⟨((1827, -7914, 1530),
    (7830, 2115, 1590), (-1914, 1098, 7965)), 0, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0114 : BasePool := (.node gPool6p3_pool3_part_0112
    gPool6p3_pool3_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0115 : BasePool := (.node gPool6p3_pool3_part_0111
    gPool6p3_pool3_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0116 : BasePool := (.leaf ⟨((4269,
    -5058, -4950), (3042, 6531, -4050), (6390, 270, 5235)), 0, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0117 : BasePool := (.leaf ⟨((2157, -7974,
    -270), (-3690, -1245, 7290), (-7074, -1782, -3885)), 0, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0118 : BasePool := (.node gPool6p3_pool3_part_0116
    gPool6p3_pool3_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0119 : BasePool := (.leaf ⟨((6525,
    -4350, 2610), (-3294, -6867, -3210), (3858, 1494, -7155)), 0, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0120 : BasePool := (.leaf ⟨((819, -7158,
    -4050), (1242, 4131, -7050), (8130, 90, 1485)), 0, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0121 : BasePool := (.node gPool6p3_pool3_part_0119
    gPool6p3_pool3_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0122 : BasePool := (.node gPool6p3_pool3_part_0118
    gPool6p3_pool3_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0123 : BasePool := (.node gPool6p3_pool3_part_0115
    gPool6p3_pool3_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0124 : BasePool := (.node gPool6p3_pool3_part_0108
    gPool6p3_pool3_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0125 : BasePool := (.node gPool6p3_pool3_part_0093
    gPool6p3_pool3_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0126 : BasePool := (.node gPool6p3_pool3_part_0062
    gPool6p3_pool3_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0127 : BasePool := (.leaf ⟨((-6867, 1494, -4350), (-3210,
    -7155, 2610), (-3294, 3858,
    6525)), 0, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0128 : BasePool := (.leaf ⟨((4323, -5886, 3870), (1890,
    -3405,
    -7290), (6786, 4698, -435)),
    0, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0129 : BasePool := (.node gPool6p3_pool3_part_0127
    gPool6p3_pool3_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0130 : BasePool := (.leaf ⟨((2835, -2670, -7290), (-3006,
    -7533, 1590), (-7158, 2106,
    -3555)), 0, 1, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0131 : BasePool := (.leaf ⟨((4269, -5058, 4950), (3042,
    6531,
    4050), (-6390, -270,
    5235)), 0, 1, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0132 : BasePool := (.node gPool6p3_pool3_part_0130
    gPool6p3_pool3_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0133 : BasePool := (.node gPool6p3_pool3_part_0129
    gPool6p3_pool3_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0134 : BasePool := (.leaf ⟨((6003, 1590, 5454), (-3654,
    -4995,
    5478),
    (4350, -6390, -2925)), 0, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0135 : BasePool := (.leaf ⟨((-2349, 6510, 4518), (-2610,
    -5085, 5970),
    (7482, 270, 3501)), 0, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0136 : BasePool := (.node gPool6p3_pool3_part_0134
    gPool6p3_pool3_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0137 : BasePool := (.leaf ⟨((7395, -2610, 2610), (2898,
    7725,
    -486),
    (-2286, 1350, 7827)), 0, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0138 : BasePool := (.leaf ⟨((5571, -3870, -4722), (-5970,
    -2115, -5310),
    (1278, 6990, -4221)), 0, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0139 : BasePool := (.node gPool6p3_pool3_part_0137
    gPool6p3_pool3_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0140 : BasePool := (.node gPool6p3_pool3_part_0136
    gPool6p3_pool3_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0141 : BasePool := (.node gPool6p3_pool3_part_0133
    gPool6p3_pool3_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0142 : BasePool := (.leaf ⟨((4269, 4950, -5058),
    (-6390, 5235, -270), (3042, 4050, 6531)), 0, 2, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0143 : BasePool := (.leaf ⟨((435, -2610, -7830), (-1278,
    7725, -2646), (8154, 1350, 3)), 0, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0144 : BasePool := (.node gPool6p3_pool3_part_0142
    gPool6p3_pool3_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0145 : BasePool := (.leaf ⟨((-3507, 5310, -5274), (-7326,
    -1245, 3618), (1530, 6210, 5235)), 0, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0146 : BasePool := (.leaf ⟨((189, -7530, -3402), (4230,
    -2835,
    6510), (-7098, -1890, 3789)), 0, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0147 : BasePool := (.node gPool6p3_pool3_part_0145
    gPool6p3_pool3_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0148 : BasePool := (.node gPool6p3_pool3_part_0144
    gPool6p3_pool3_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0149 : BasePool := (.leaf ⟨((7395, -90, 3690), (-522,
    -8205, 846), (3654, -990, -7347)), 0, 3, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0150 : BasePool := (.leaf ⟨((5235, -6210, -1530), (3618,
    1245,
    7326), (-5274, -5310, 3507)), 0, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0151 : BasePool := (.node gPool6p3_pool3_part_0149
    gPool6p3_pool3_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0152 : BasePool := (.leaf ⟨((-6579, 1110, -4878), (-3690,
    4365, 5970), (3378, 6930, -2979)), 0, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0153 : BasePool := (.leaf ⟨((7875, -1890, 1650), (2238,
    2835,
    -7434), (1134, 7530, 3213)), 0, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0154 : BasePool := (.node gPool6p3_pool3_part_0152
    gPool6p3_pool3_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0155 : BasePool := (.node gPool6p3_pool3_part_0151
    gPool6p3_pool3_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0156 : BasePool := (.node gPool6p3_pool3_part_0148
    gPool6p3_pool3_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0157 : BasePool := (.node gPool6p3_pool3_part_0141
    gPool6p3_pool3_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0158 : BasePool := (.leaf ⟨((-7101,
    630, -4182), (-3270, 4365, 6210), (2682, 6990, -3501)), 0, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0159 : BasePool := (.leaf ⟨((4995, -6210,
    2190), (2562, 4365, 6534), (-6066, -3270, 4563)), 0, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0160 : BasePool := (.node gPool6p3_pool3_part_0158
    gPool6p3_pool3_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0161 : BasePool := (.leaf ⟨((2349,
    -7482, -2610), (4518, 3501, -5970), (6510, 270, 5085)), 0, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0162 : BasePool := (.leaf ⟨((5085, 270,
    -6510), (-834, -8163, -990), (-6462, 1266, -4995)), 0, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0163 : BasePool := (.node gPool6p3_pool3_part_0161
    gPool6p3_pool3_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0164 : BasePool := (.node gPool6p3_pool3_part_0160
    gPool6p3_pool3_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0165 : BasePool := (.leaf ⟨((3,
    -5454, -6210), (1890, -6045, 5310), (-8046, -1422, 1245)), 0, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0166 : BasePool := (.leaf ⟨((7347, 3654,
    -990), (-3690, 7395, -90), (846, 522, 8205)), 0, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0167 : BasePool := (.node gPool6p3_pool3_part_0165
    gPool6p3_pool3_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0168 : BasePool := (.leaf ⟨((-4995, -1590,
    6390), (3654, 6003, 4350), (-5478, 5454, -2925)), 0, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0169 : BasePool := (.leaf ⟨((8163, -834, 990),
    (270, -5085, -6510), (1266, 6462, -4995)), 0, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0170 : BasePool := (.node gPool6p3_pool3_part_0168
    gPool6p3_pool3_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0171 : BasePool := (.node gPool6p3_pool3_part_0167
    gPool6p3_pool3_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0172 : BasePool := (.node gPool6p3_pool3_part_0164
    gPool6p3_pool3_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0173 : BasePool := (.leaf ⟨((7101, 2682, -3270), (-4182,
    3501,
    -6210), (-630, 6990, 4365)), 0, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0174 : BasePool := (.leaf ⟨((4995, 2190, -6210), (-6066,
    4563,
    -3270), (2562, 6534, 4365)), 0, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0175 : BasePool := (.node gPool6p3_pool3_part_0173
    gPool6p3_pool3_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0176 : BasePool := (.leaf ⟨((-963, 5634, 5970), (8130,
    1485,
    -90), (-1134, 5862, -5715)), 0, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0177 : BasePool := (.leaf ⟨((-8259, 162, 270), (-162, 3891,
    -7290), (-270, -7290, -3885)), 0, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0178 : BasePool := (.node gPool6p3_pool3_part_0176
    gPool6p3_pool3_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0179 : BasePool := (.node gPool6p3_pool3_part_0175
    gPool6p3_pool3_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0180 : BasePool := (.leaf ⟨((-7875, -2454, -522), (-2250,
    6147, 5046), (-1110, 4950, -6525)), 0, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0181 : BasePool := (.leaf ⟨((-6435, -5166, 462), (-4830,
    6237,
    2466), (-1890, 1650, -7875)), 0, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0182 : BasePool := (.node gPool6p3_pool3_part_0180
    gPool6p3_pool3_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0183 : BasePool := (.leaf ⟨((-3555, 6282, 4026), (-1590,
    -4995, 6390), (7290, 1974, 3357)), 0, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0184 : BasePool := (.leaf ⟨((2205, -234, -7962), (-3210,
    -7587, -666), (-7290, 3270, -2115)), 0, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0185 : BasePool := (.node gPool6p3_pool3_part_0183
    gPool6p3_pool3_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0186 : BasePool := (.node gPool6p3_pool3_part_0182
    gPool6p3_pool3_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0187 : BasePool := (.node gPool6p3_pool3_part_0179
    gPool6p3_pool3_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0188 : BasePool := (.node gPool6p3_pool3_part_0172
    gPool6p3_pool3_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0189 : BasePool := (.node gPool6p3_pool3_part_0157
    gPool6p3_pool3_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0190 : BasePool := (.leaf ⟨((7725, -2898, 486), (-2610,
    -7395,
    -2610), (1350,
    2286, -7827)), 0, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0191 : BasePool := (.leaf ⟨((-5565, 4230, -4410), (4410,
    6909,
    1062), (4230, -1638,
    -6909)), 0, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0192 : BasePool := (.node gPool6p3_pool3_part_0190
    gPool6p3_pool3_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0193 : BasePool := (.leaf ⟨((5085, -6462, 834), (-6510,
    -4995,
    990), (-270, -1266,
    -8163)), 0, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0194 : BasePool := (.leaf ⟨((-435, -7290, -3870), (-7830,
    -861, 2502), (-2610, 3798,
    -6861)), 0, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0195 : BasePool := (.node gPool6p3_pool3_part_0193
    gPool6p3_pool3_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0196 : BasePool := (.node gPool6p3_pool3_part_0192
    gPool6p3_pool3_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0197 : BasePool := (.leaf ⟨((6525, 4698, 1914), (-1110,
    4365,
    -6930),
    (-4950, 5214, 4077)), 0, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0198 : BasePool := (.leaf ⟨((-6045, 3114, -4698), (-4410,
    1677, 6786),
    (3510, 7470, 435)), 0, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0199 : BasePool := (.node gPool6p3_pool3_part_0197
    gPool6p3_pool3_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0200 : BasePool := (.leaf ⟨((-7395, -3654, -522), (-90,
    1347,
    -8154),
    (3690, -7290, -1245)), 0, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0201 : BasePool := (.leaf ⟨((-3885, 7074, 1782), (270,
    2157,
    -7974), (-7290,
    -3690, -1245)), 0, 5, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0202 : BasePool := (.node gPool6p3_pool3_part_0200
    gPool6p3_pool3_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0203 : BasePool := (.node gPool6p3_pool3_part_0199
    gPool6p3_pool3_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0204 : BasePool := (.node gPool6p3_pool3_part_0196
    gPool6p3_pool3_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0205 : BasePool := (.leaf ⟨((6525, -5046, -522), (-1350,
    -2547, 7746), (-4890, -6030, -2835)), 0, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0206 : BasePool := (.leaf ⟨((6435, -4410, 2730), (-2730,
    819,
    7758), (-4410, -6942, -819)), 0, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0207 : BasePool := (.node gPool6p3_pool3_part_0205
    gPool6p3_pool3_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0208 : BasePool := (.leaf ⟨((6525, 522, -5046), (-1110,
    -7875, -2250), (-4950, 2454, -6147)), 0, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0209 : BasePool := (.leaf ⟨((4365, 5046, -4878), (-630,
    6003,
    5646), (6990, -2610, 3555)), 0, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0210 : BasePool := (.node gPool6p3_pool3_part_0208
    gPool6p3_pool3_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0211 : BasePool := (.node gPool6p3_pool3_part_0207
    gPool6p3_pool3_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0212 : BasePool := (.leaf ⟨((915, -6174, -5418),
    (-6930, -3507, 2826), (-4410, 4230, -5565)), 0, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0213 : BasePool := (.leaf ⟨((-7725, -2934, 162),
    (-2250, 5613, -5634), (1890, -5310, -6045)), 0, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0214 : BasePool := (.node gPool6p3_pool3_part_0212
    gPool6p3_pool3_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0215 : BasePool := (.leaf ⟨((-1485, 5862,
    5634), (90, -5715, 5970), (8130, 1134, 963)), 0, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0216 : BasePool := (.leaf ⟨((-6045, 5634, -162),
    (-5310, -5613, 2934), (1890, 2250, 7725)), 0, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0217 : BasePool := (.node gPool6p3_pool3_part_0215
    gPool6p3_pool3_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0218 : BasePool := (.node gPool6p3_pool3_part_0214
    gPool6p3_pool3_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0219 : BasePool := (.node gPool6p3_pool3_part_0211
    gPool6p3_pool3_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0220 : BasePool := (.node gPool6p3_pool3_part_0204
    gPool6p3_pool3_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0221 : BasePool := (.leaf ⟨((-7965, -2178, 354), (-2190,
    7965,
    -270), (-270, -354, -8253)), 0, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0222 : BasePool := (.leaf ⟨((4365, -6210, -3270), (6990,
    3501,
    2682), (-630, -4182, 7101)), 0, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0223 : BasePool := (.node gPool6p3_pool3_part_0221
    gPool6p3_pool3_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0224 : BasePool := (.leaf ⟨((5085, 5670, -3210), (-5370,
    1341,
    -6138), (-3690, 5862, 4509)), 0, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0225 : BasePool := (.leaf ⟨((-7395, 3654, -522), (3690,
    7347,
    -846), (90, -990, -8205)), 0, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0226 : BasePool := (.node gPool6p3_pool3_part_0224
    gPool6p3_pool3_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0227 : BasePool := (.node gPool6p3_pool3_part_0223
    gPool6p3_pool3_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0228 : BasePool := (.leaf ⟨((-2835, 7758, -294), (6510,
    2205,
    -4590), (-4230, -1806, -6867)), 0, 6, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0229 : BasePool := (.leaf ⟨((-7875, 2466, 462), (1650,
    6237,
    -5166), (-1890, -4830, -6435)), 0, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0230 : BasePool := (.node gPool6p3_pool3_part_0228
    gPool6p3_pool3_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0231 : BasePool := (.leaf ⟨((4365, 630, -6990), (3270,
    7101,
    2682), (6210, -4182, 3501)), 0, 6, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0232 : BasePool := (.leaf ⟨((2465, -1420, -7760), (-7540,
    -2815, -1880), (-2320, 7640, -2135)), 2, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0233 : BasePool := (.node gPool6p3_pool3_part_0231
    gPool6p3_pool3_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0234 : BasePool := (.node gPool6p3_pool3_part_0230
    gPool6p3_pool3_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0235 : BasePool := (.node gPool6p3_pool3_part_0227
    gPool6p3_pool3_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0236 : BasePool := (.leaf ⟨((3655, -2260, -7060), (4540,
    6905,
    140), (5860, -3940, 4295)),
    4, 0, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0237 : BasePool := (.leaf ⟨((7965, 270, 2190), (-354, 8253,
    270), (-2178, -354, 7965)), 0, 1, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0238 : BasePool := (.node gPool6p3_pool3_part_0236
    gPool6p3_pool3_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0239 : BasePool := (.leaf ⟨((99, 7482, 3510), (-6282, 2349,
    -4830), (-5370, -2610, 5715)), 0, 1, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0240 : BasePool := (.leaf ⟨((-3507, 5274, 5310), (-1530,
    5235,
    -6210), (-7326, -3618, -1245)), 0, 1, 7,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0241 : BasePool := (.node gPool6p3_pool3_part_0239
    gPool6p3_pool3_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0242 : BasePool := (.node gPool6p3_pool3_part_0238
    gPool6p3_pool3_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0243 : BasePool := (.leaf ⟨((-7587, 234, 3270), (3210,
    2205,
    7290), (-666, 7962, -2115)), 0,
    1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0244 : BasePool := (.leaf ⟨((4749, -5418, 4050), (2682,
    6051,
    4950), (-6210, -1530, 5235)), 0, 1, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0245 : BasePool := (.node gPool6p3_pool3_part_0243
    gPool6p3_pool3_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0246 : BasePool := (.leaf ⟨((5613, -666, 6030), (90, -8205,
    -990), (6066, 738, -5565)), 0, 1, 13,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0247 : BasePool := (.leaf ⟨((-4851, 1782, 6450), (-6618,
    -99,
    -4950), (-990, -8070, 1485)), 0, 1, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0248 : BasePool := (.node gPool6p3_pool3_part_0246
    gPool6p3_pool3_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0249 : BasePool := (.node gPool6p3_pool3_part_0245
    gPool6p3_pool3_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0250 : BasePool := (.node gPool6p3_pool3_part_0242
    gPool6p3_pool3_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0251 : BasePool := (.node gPool6p3_pool3_part_0235
    gPool6p3_pool3_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0252 : BasePool := (.node gPool6p3_pool3_part_0220
    gPool6p3_pool3_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0253 : BasePool := (.node gPool6p3_pool3_part_0189
    gPool6p3_pool3_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0254 : BasePool := (.node gPool6p3_pool3_part_0126
    gPool6p3_pool3_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0255 : BasePool := (.leaf ⟨((1347, -8154, -90),
    (-7290, -1245, 3690), (-3654, -522, -7395)), 0, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0256 : BasePool := (.leaf ⟨((-1677, 3114, 7470),
    (4410, -6045, 3510), (6786, 4698, -435)), 0, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0257 : BasePool := (.node gPool6p3_pool3_part_0255
    gPool6p3_pool3_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0258 : BasePool := (.leaf ⟨((3069, -6450, -4158),
    (7470, 1485, 3210), (-1758, -4950, 6381)), 0, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0259 : BasePool := (.leaf ⟨((5565, -4410, -4230), (5418,
    915, 6174), (-2826, -6930, 3507)), 0, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0260 : BasePool := (.node gPool6p3_pool3_part_0258
    gPool6p3_pool3_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0261 : BasePool := (.node gPool6p3_pool3_part_0257
    gPool6p3_pool3_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0262 : BasePool := (.leaf ⟨((-7395, -3690, 90),
    (522, -1245, -8154), (3654, -7290, 1347)), 0, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0263 : BasePool := (.leaf ⟨((3069, -7470, -1758),
    (-6450, -1485, -4950), (4158, 3210, -6381)), 0, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0264 : BasePool := (.node gPool6p3_pool3_part_0262
    gPool6p3_pool3_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0265 : BasePool := (.leaf ⟨((2925, -6390,
    -4350), (3702, -2925, 6786), (-6786, -4350, 1827)), 0, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0266 : BasePool := (.leaf ⟨((6147, -4950,
    -2454), (-5046, -6525, 522), (-2250, 1110, -7875)), 0, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0267 : BasePool := (.node gPool6p3_pool3_part_0265
    gPool6p3_pool3_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0268 : BasePool := (.node gPool6p3_pool3_part_0264
    gPool6p3_pool3_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0269 : BasePool := (.node gPool6p3_pool3_part_0261
    gPool6p3_pool3_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0270 : BasePool := (.leaf ⟨((-6093, 3870, 4026), (3426,
    -2115,
    7218), (4410, 6990, -45)), 0, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0271 : BasePool := (.leaf ⟨((2349, -7830, -1218), (3270,
    2115,
    -7290), (7218, 1590, 3699)), 0, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0272 : BasePool := (.node gPool6p3_pool3_part_0270
    gPool6p3_pool3_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0273 : BasePool := (.leaf ⟨((7389, 2730, 2502), (90, -5715,
    5970), (3702, -5310, -5139)), 0, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0274 : BasePool := (.leaf ⟨((-2547,
    7470, 2454), (2946, -1485, 7578), (7290, 3210, -2205)), 0, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0275 : BasePool := (.node gPool6p3_pool3_part_0273
    gPool6p3_pool3_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0276 : BasePool := (.node gPool6p3_pool3_part_0272
    gPool6p3_pool3_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0277 : BasePool := (.leaf ⟨((-7395, -2610, -2610), (2142,
    1725, -7794), (3006, -7650, -867)), 0, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0278 : BasePool := (.leaf ⟨((-7395, -2610, -2610), (-2898,
    7725, 486), (2286, 1350, -7827)), 0, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0279 : BasePool := (.node gPool6p3_pool3_part_0277
    gPool6p3_pool3_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0280 : BasePool := (.leaf ⟨((-1971, 270, 8022), (-2190,
    -7965,
    -270), (7722, -2190, 1971)), 0, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0281 : BasePool := (.leaf ⟨((-1683, 6510, 4806), (-594,
    -4995,
    6558), (8070, 990, 1485)), 0, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0282 : BasePool := (.node gPool6p3_pool3_part_0280
    gPool6p3_pool3_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0283 : BasePool := (.node gPool6p3_pool3_part_0279
    gPool6p3_pool3_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0284 : BasePool := (.node gPool6p3_pool3_part_0276
    gPool6p3_pool3_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0285 : BasePool := (.node gPool6p3_pool3_part_0269
    gPool6p3_pool3_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0286 : BasePool := (.leaf ⟨((-3501, 6210, 4182), (6990,
    4365,
    -630), (-2682, 3270, -7101)),
    0, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0287 : BasePool := (.leaf ⟨((-6003, -2610, 5046), (-5646,
    3555, -4878), (-630, -6990, -4365)), 0,
    2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0288 : BasePool := (.node gPool6p3_pool3_part_0286
    gPool6p3_pool3_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0289 : BasePool := (.leaf ⟨((6723, 4410, 1914), (4614,
    -4995,
    -4698), (-1350, 4890, -6525)),
    0, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0290 : BasePool := (.leaf ⟨((-1485, 990, 8070), (-6558,
    -4995,
    -594), (4806, -6510, 1683)), 0, 2,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0291 : BasePool := (.node gPool6p3_pool3_part_0289
    gPool6p3_pool3_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0292 : BasePool := (.node gPool6p3_pool3_part_0288
    gPool6p3_pool3_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0293 : BasePool := (.leaf ⟨((6525, -4890, 1350), (-522,
    -2835,
    -7746), (5046, 6030,
    -2547)), 0, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0294 : BasePool := (.leaf ⟨((2835, 1890, -7530), (2238,
    -7875,
    -1134), (-7434, -1650,
    -3213)), 0, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0295 : BasePool := (.node gPool6p3_pool3_part_0293
    gPool6p3_pool3_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0296 : BasePool := (.leaf ⟨((6237, -1650, -5166), (-2466,
    -7875, -462), (-4830,
    1890, -6435)), 0, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0297 : BasePool := (.leaf ⟨((-5139, 5970, 2502), (-5310,
    -5715, 2730), (3702, 90,
    7389)), 0, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0298 : BasePool := (.node gPool6p3_pool3_part_0296
    gPool6p3_pool3_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0299 : BasePool := (.node gPool6p3_pool3_part_0295
    gPool6p3_pool3_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0300 : BasePool := (.node gPool6p3_pool3_part_0292
    gPool6p3_pool3_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0301 : BasePool := (.leaf ⟨((-1485, 2190, 7830), (-7902,
    1485,
    -1914), (-1914, -7830, 1827)), 0, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0302 : BasePool := (.leaf ⟨((2835, -7290, 2670), (-7158,
    -3555,
    -2106), (3006, -1590, -7533)), 0, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0303 : BasePool := (.node gPool6p3_pool3_part_0301
    gPool6p3_pool3_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0304 : BasePool := (.leaf ⟨((621, -4830, -6678), (1890,
    -6435, 4830), (-8022, -1890, 621)), 0, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0305 : BasePool := (.leaf ⟨((-8109, -1530, 462), (-1590,
    7965,
    -1530), (-162, -1590, -8109)), 0, 3, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0306 : BasePool := (.node gPool6p3_pool3_part_0304
    gPool6p3_pool3_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0307 : BasePool := (.node gPool6p3_pool3_part_0303
    gPool6p3_pool3_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0308 : BasePool := (.leaf ⟨((-3357, -1974, 7290),
    (-6390, 4995, -1590), (-4026, -6282, -3555)), 0, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0309 : BasePool := (.leaf ⟨((3555, -7290, -1590),
    (-4026, -3357, 6390), (-6282, -1974, -4995)), 0, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0310 : BasePool := (.node gPool6p3_pool3_part_0308
    gPool6p3_pool3_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0311 : BasePool := (.leaf ⟨((3123, -3114,
    -6990), (-4890, 4995, -4410), (5886, 5802, 45)), 0, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0312 : BasePool := (.leaf ⟨((3213, -7434, 1650),
    (-7530, -2835, 1890), (-1134, -2238, -7875)), 0, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0313 : BasePool := (.node gPool6p3_pool3_part_0311
    gPool6p3_pool3_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0314 : BasePool := (.node gPool6p3_pool3_part_0310
    gPool6p3_pool3_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0315 : BasePool := (.node gPool6p3_pool3_part_0307
    gPool6p3_pool3_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0316 : BasePool := (.node gPool6p3_pool3_part_0300
    gPool6p3_pool3_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0317 : BasePool := (.node gPool6p3_pool3_part_0285
    gPool6p3_pool3_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0318 : BasePool := (.leaf ⟨((7533, 3006, -1590), (2670,
    -2835,
    7290), (2106, -7158, -3555)), 0, 4, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0319 : BasePool := (.leaf ⟨((-7725, -162, 2934), (1890,
    6045,
    5310), (-2250, 5634, -5613)), 0, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0320 : BasePool := (.node gPool6p3_pool3_part_0318
    gPool6p3_pool3_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0321 : BasePool := (.leaf ⟨((-6525, -522, -5046), (1110,
    7875,
    -2250), (4950, -2454, -6147)), 0, 5, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0322 : BasePool := (.leaf ⟨((-6525, 522, 5046), (4890,
    2835,
    6030), (-1350, 7746, -2547)), 0, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0323 : BasePool := (.node gPool6p3_pool3_part_0321
    gPool6p3_pool3_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0324 : BasePool := (.node gPool6p3_pool3_part_0320
    gPool6p3_pool3_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0325 : BasePool := (.leaf ⟨((2925, -7314, -2502), (7650,
    3123,
    -186), (1110, -2250, 7875)), 0, 5,
    7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0326 : BasePool := (.leaf ⟨((-5085, 6510, -270), (2610,
    2349,
    7482), (5970, 4518, -3501)), 0, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0327 : BasePool := (.node gPool6p3_pool3_part_0325
    gPool6p3_pool3_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0328 : BasePool := (.leaf ⟨((-3555, -4026, 6282), (7290,
    -3357, 1974), (1590, 6390, 4995)), 0, 5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0329 : BasePool := (.leaf ⟨((7155, -4122, 354), (3210,
    5085,
    -5670), (2610, 5046, 6003)), 0, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0330 : BasePool := (.node gPool6p3_pool3_part_0328
    gPool6p3_pool3_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0331 : BasePool := (.node gPool6p3_pool3_part_0327
    gPool6p3_pool3_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0332 : BasePool := (.node gPool6p3_pool3_part_0324
    gPool6p3_pool3_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0333 : BasePool := (.leaf ⟨((-5715, -5862, 1134), (-90,
    -1485,
    -8130), (5970, -5634, 963)), 0, 5,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0334 : BasePool := (.leaf ⟨((1485, -7578, -2946), (-3210,
    2205, -7290), (7470, 2454, -2547)), 0, 6, 2,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0335 : BasePool := (.node gPool6p3_pool3_part_0333
    gPool6p3_pool3_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0336 : BasePool := (.leaf ⟨((7155, 162, 4134), (-2190,
    7155,
    3510), (-3510, -4134, 6237)), 0, 6, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0337 : BasePool := (.leaf ⟨((-4995, 5802, 3114), (-4410,
    -45,
    -6990), (-4890, -5886, 3123)), 0, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0338 : BasePool := (.node gPool6p3_pool3_part_0336
    gPool6p3_pool3_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0339 : BasePool := (.node gPool6p3_pool3_part_0335
    gPool6p3_pool3_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0340 : BasePool := (.leaf ⟨((5085, -3690, 5370), (-3210,
    4509,
    6138), (-5670, -5862, 1341)), 0, 6,
    5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0341 : BasePool := (.leaf ⟨((2115, -3270, -7290), (7830,
    2349,
    1218), (1590, -7218, 3699)), 0, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0342 : BasePool := (.node gPool6p3_pool3_part_0340
    gPool6p3_pool3_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0343 : BasePool := (.leaf ⟨((5085, -5970, 2610), (-270,
    -3501,
    -7482), (6510, 4518, -2349)), 0, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0344 : BasePool := (.leaf ⟨((2115, -7830, 1590), (-3270,
    -2349, -7218), (7290, 1218, -3699)), 0, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0345 : BasePool := (.node gPool6p3_pool3_part_0343
    gPool6p3_pool3_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0346 : BasePool := (.node gPool6p3_pool3_part_0342
    gPool6p3_pool3_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0347 : BasePool := (.node gPool6p3_pool3_part_0339
    gPool6p3_pool3_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0348 : BasePool := (.node gPool6p3_pool3_part_0332
    gPool6p3_pool3_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0349 : BasePool := (.leaf ⟨((7965, 2190, -270), (-270,
    1971,
    8022), (2190, -7722,
    1971)), 0, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0350 : BasePool := (.leaf ⟨((-6525, -4722, -1854), (-2610,
    5715, -5370), (4350, -3654,
    -6003)), 0, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0351 : BasePool := (.node gPool6p3_pool3_part_0349
    gPool6p3_pool3_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0352 : BasePool := (.leaf ⟨((-5565, -2826, 5418), (-4230,
    -3507, -6174), (4410,
    -6930, 915)), 0, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0353 : BasePool := (.leaf ⟨((-1015, 200, 8200), (-5800,
    5825,
    -860), (-5800, -5860,
    -575)), 2, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0354 : BasePool := (.node gPool6p3_pool3_part_0352
    gPool6p3_pool3_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0355 : BasePool := (.node gPool6p3_pool3_part_0351
    gPool6p3_pool3_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0356 : BasePool := (.leaf ⟨((-5085, 5970, 2610), (-6174,
    -3357, -4350),
    (-2082, -4626, 6525)), 0, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0357 : BasePool := (.leaf ⟨((4269, 3042, -6390), (-5058,
    6531,
    -270), (4950,
    4050, 5235)), 0, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0358 : BasePool := (.node gPool6p3_pool3_part_0356
    gPool6p3_pool3_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0359 : BasePool := (.leaf ⟨((-6051, 2682, 4950), (-5418,
    -4749, -4050), (1530,
    -6210, 5235)), 0, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0360 : BasePool := (.leaf ⟨((6909, -1638, 4230), (1062,
    -6909,
    -4410), (4410, 4230,
    -5565)), 0, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0361 : BasePool := (.node gPool6p3_pool3_part_0359
    gPool6p3_pool3_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0362 : BasePool := (.node gPool6p3_pool3_part_0358
    gPool6p3_pool3_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0363 : BasePool := (.node gPool6p3_pool3_part_0355
    gPool6p3_pool3_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0364 : BasePool := (.leaf ⟨((-8253, -354, 270), (-270,
    7965,
    2190), (-354, 2178, -7965)), 0, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0365 : BasePool := (.leaf ⟨((3837, 666, -7290), (-2250,
    -7725,
    -1890),
    (-6966, 2862, -3405)), 0, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0366 : BasePool := (.node gPool6p3_pool3_part_0364
    gPool6p3_pool3_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0367 : BasePool := (.leaf ⟨((5715, 5970, -90), (1134, -963,
    8130),
    (5862, -5634, -1485)), 0, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0368 : BasePool := (.leaf ⟨((-7875, -2250, -1110), (-186,
    -3123, 7650),
    (-2502, 7314, 2925)), 0, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0369 : BasePool := (.node gPool6p3_pool3_part_0367
    gPool6p3_pool3_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0370 : BasePool := (.node gPool6p3_pool3_part_0366
    gPool6p3_pool3_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0371 : BasePool := (.leaf ⟨((8205, 90, -990), (-666, -5613,
    -6030), (-738, 6066, -5565)), 0, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0372 : BasePool := (.leaf ⟨((7875, 1890, 1650), (462,
    -6435,
    5166),
    (2466, -4830, -6237)), 0, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0373 : BasePool := (.node gPool6p3_pool3_part_0371
    gPool6p3_pool3_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0374 : BasePool := (.leaf ⟨((-8163, -270, 1266), (-834,
    -5085,
    -6462), (990, -6510, 4995)), 0, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0375 : BasePool := (.leaf ⟨((6093, 4410, -3426), (4026, 45,
    7218),
    (3870, -6990, -2115)), 0, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0376 : BasePool := (.node gPool6p3_pool3_part_0374
    gPool6p3_pool3_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0377 : BasePool := (.node gPool6p3_pool3_part_0373
    gPool6p3_pool3_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0378 : BasePool := (.node gPool6p3_pool3_part_0370
    gPool6p3_pool3_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0379 : BasePool := (.node gPool6p3_pool3_part_0363
    gPool6p3_pool3_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0380 : BasePool := (.node gPool6p3_pool3_part_0348
    gPool6p3_pool3_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0381 : BasePool := (.node gPool6p3_pool3_part_0317
    gPool6p3_pool3_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0382 : BasePool := (.leaf ⟨((5139, -5310, 3702), (-5970,
    -5715, 90), (2502, -2730, -7389)), 0, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0383 : BasePool := (.leaf ⟨((4221,
    -6990, 1278), (-5310, -2115, 5970), (-4722, -3870, -5571)), 0, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0384 : BasePool := (.node gPool6p3_pool3_part_0382
    gPool6p3_pool3_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0385 : BasePool := (.leaf ⟨((-1827, 7830, 1914), (7914,
    2115,
    -1098), (-1530, 1590, -7965)), 0, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0386 : BasePool := (.leaf ⟨((2157, -270, -7974), (-7074,
    -3885, -1782), (-3690, 7290, -1245)), 0, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0387 : BasePool := (.node gPool6p3_pool3_part_0385
    gPool6p3_pool3_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0388 : BasePool := (.node gPool6p3_pool3_part_0384
    gPool6p3_pool3_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0389 : BasePool := (.leaf ⟨((6435, -1890, 4830), (-462,
    -7875,
    -2466), (5166, 1650, -6237)), 0, 2, 19,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0390 : BasePool := (.leaf ⟨((-1245, 6210, 5310), (3618,
    5235,
    -5274), (-7326, 1530, -3507)), 0, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0391 : BasePool := (.node gPool6p3_pool3_part_0389
    gPool6p3_pool3_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0392 : BasePool := (.leaf ⟨((-4509, 3690, 5862), (-3210,
    5085,
    -5670), (-6138, -5370, -1341)), 0, 3, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0393 : BasePool := (.leaf ⟨((7293, 3510, -1674), (1674,
    -6045,
    -5382), (-3510, 4410, -6045)), 0, 3, 18,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0394 : BasePool := (.node gPool6p3_pool3_part_0392
    gPool6p3_pool3_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0395 : BasePool := (.node gPool6p3_pool3_part_0391
    gPool6p3_pool3_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0396 : BasePool := (.node gPool6p3_pool3_part_0388
    gPool6p3_pool3_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0397 : BasePool := (.leaf ⟨((5085, 5046, -4122), (-5670,
    6003,
    354), (3210, 2610,
    7155)), 0, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0398 : BasePool := (.leaf ⟨((-5565, 6030, -990), (-990,
    -2211,
    -7902), (-6030, -5202,
    2211)), 0, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0399 : BasePool := (.node gPool6p3_pool3_part_0397
    gPool6p3_pool3_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0400 : BasePool := (.leaf ⟨((-6435, 5166, 462), (4830,
    6237,
    -2466), (-1890, -1650,
    -7875)), 0, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0401 : BasePool := (.leaf ⟨((8205, 666, -738), (90, 5613,
    6066), (990, -6030, 5565)), 0,
    6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0402 : BasePool := (.node gPool6p3_pool3_part_0400
    gPool6p3_pool3_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0403 : BasePool := (.node gPool6p3_pool3_part_0399
    gPool6p3_pool3_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0404 : BasePool := (.leaf ⟨((-5715, 5886, 1002), (4830,
    5373,
    -4014), (-3510, -2190,
    -7155)), 0, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0405 : BasePool := (.leaf ⟨((-7395, 522, 3654), (-3690,
    -1245,
    -7290), (90, -8154, 1347)),
    0, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0406 : BasePool := (.node gPool6p3_pool3_part_0404
    gPool6p3_pool3_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0407 : BasePool := (.leaf ⟨((-4865, 6580, -1160), (5428,
    4729,
    4060), (3896, 1628, -7105)),
    1, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0408 : BasePool := (.leaf ⟨((4639, -3248, -6020), (1120,
    -6815, 4540), (-6748, -3364, -3385)), 1, 1,
    3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0409 : BasePool := (.node gPool6p3_pool3_part_0407
    gPool6p3_pool3_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0410 : BasePool := (.node gPool6p3_pool3_part_0406
    gPool6p3_pool3_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0411 : BasePool := (.node gPool6p3_pool3_part_0403
    gPool6p3_pool3_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0412 : BasePool := (.node gPool6p3_pool3_part_0396
    gPool6p3_pool3_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0413 : BasePool := (.leaf ⟨((599, 3632, 7400), (8240, -55,
    -640), (-232,
    7424, -3625)), 1, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0414 : BasePool := (.leaf ⟨((-7865, -20, -2540), (-692,
    7969,
    2080), (2444, 2192,
    -7585)), 1, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0415 : BasePool := (.node gPool6p3_pool3_part_0413
    gPool6p3_pool3_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0416 : BasePool := (.leaf ⟨((5879, -328, -5800), (-4280,
    5335,
    -4640), (3928,
    6304, 3625)), 1, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0417 : BasePool := (.leaf ⟨((-7105, -3640, -2140), (2552,
    -7039, 3500), (-3364, 2348,
    7175)), 1, 1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0418 : BasePool := (.node gPool6p3_pool3_part_0416
    gPool6p3_pool3_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0419 : BasePool := (.node gPool6p3_pool3_part_0415
    gPool6p3_pool3_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0420 : BasePool := (.leaf ⟨((-7519, -2092, 2720), (-3380,
    3385, -6740),
    (592, -7244, -3935)), 1, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0421 : BasePool := (.leaf ⟨((7801, -1532, 2260), (-580,
    -7615,
    -3160), (2668,
    2824, -7295)), 1, 1, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0422 : BasePool := (.node gPool6p3_pool3_part_0420
    gPool6p3_pool3_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0423 : BasePool := (.leaf ⟨((3265, -440, -7580), (3704,
    7295,
    1172), (6628,
    -3860, 3079)), 1, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0424 : BasePool := (.leaf ⟨((-5345, 3760, -5060), (2624,
    -4705, -6268), (-5732,
    -5660, 1849)), 1, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0425 : BasePool := (.node gPool6p3_pool3_part_0423
    gPool6p3_pool3_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0426 : BasePool := (.node gPool6p3_pool3_part_0422
    gPool6p3_pool3_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0427 : BasePool := (.node gPool6p3_pool3_part_0419
    gPool6p3_pool3_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0428 : BasePool := (.leaf ⟨((7801, 580, 2668), (-2332,
    -2785,
    7424), (1420, -7760, -2465)), 1, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0429 : BasePool := (.leaf ⟨((6391, -5240, 88), (1288, 1705,
    7984),
    (-5080, -6160, 2135)), 1, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0430 : BasePool := (.node gPool6p3_pool3_part_0428
    gPool6p3_pool3_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0431 : BasePool := (.leaf ⟨((8225, 140, 800), (-724, -2425,
    7868),
    (368, -7900, -2401)), 1, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0432 : BasePool := (.leaf ⟨((6719, -1000, -4708), (4808,
    1025,
    6644), (-220,
    -8140, 1415)), 1, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0433 : BasePool := (.node gPool6p3_pool3_part_0431
    gPool6p3_pool3_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0434 : BasePool := (.node gPool6p3_pool3_part_0430
    gPool6p3_pool3_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0435 : BasePool := (.leaf ⟨((7841, -2260, -1312), (-2612,
    -6905,
    -3716), (-80, 3940, -7265)), 1, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0436 : BasePool := (.leaf ⟨((6335, -4840, 2180), (-56,
    -3455,
    -7508),
    (5308, 5740, -2681)), 1, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0437 : BasePool := (.node gPool6p3_pool3_part_0435
    gPool6p3_pool3_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0438 : BasePool := (.leaf ⟨((673, -6740, -4736), (8140,
    -185,
    1420),
    (-1264, -4780, 6623)), 1, 2, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0439 : BasePool := (.leaf ⟨((641, 680, -8212), (6712, 4735,
    916), (4780,
    -6740, -185)), 1, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0440 : BasePool := (.node gPool6p3_pool3_part_0438
    gPool6p3_pool3_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0441 : BasePool := (.node gPool6p3_pool3_part_0437
    gPool6p3_pool3_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0442 : BasePool := (.node gPool6p3_pool3_part_0434
    gPool6p3_pool3_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0443 : BasePool := (.node gPool6p3_pool3_part_0427
    gPool6p3_pool3_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0444 : BasePool := (.node gPool6p3_pool3_part_0412
    gPool6p3_pool3_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0445 : BasePool := (.leaf ⟨((7585, -2540,
    2080), (2444, 7865, 692), (-2192, -20, 7969)), 1, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0446 : BasePool := (.leaf ⟨((-319, -4060, -7192),
    (6692, -4345, 2156), (-4840, -5740, 3455)), 1, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0447 : BasePool := (.node gPool6p3_pool3_part_0445
    gPool6p3_pool3_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0448 : BasePool := (.leaf ⟨((-6217, -5440,
    -256), (-5440, 6185, 680), (-256, 680, -8233)), 1, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0449 : BasePool := (.leaf ⟨((2785, 4540, -6320),
    (-6556, 4985, 692), (4192, 4780, 5281)), 1, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0450 : BasePool := (.node gPool6p3_pool3_part_0448
    gPool6p3_pool3_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0451 : BasePool := (.node gPool6p3_pool3_part_0447
    gPool6p3_pool3_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0452 : BasePool := (.leaf ⟨((-1439, 6880,
    4348), (-5648, 2335, -5564), (-5860, -3940, 4295)), 1, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0453 : BasePool := (.leaf ⟨((-6497, 220,
    5104), (-5060, -1415, -6380), (704, -8140, 1247)), 1, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0454 : BasePool := (.node gPool6p3_pool3_part_0452
    gPool6p3_pool3_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0455 : BasePool := (.leaf ⟨((4417,
    -5960, -3644), (6680, 4865, 140), (2044, -3020, 7417)), 1, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0456 : BasePool := (.leaf ⟨((7609, 3220,
    -212), (3188, -7585, -784), (-500, 640, -8225)), 1, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0457 : BasePool := (.node gPool6p3_pool3_part_0455
    gPool6p3_pool3_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0458 : BasePool := (.node gPool6p3_pool3_part_0454
    gPool6p3_pool3_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0459 : BasePool := (.node gPool6p3_pool3_part_0451
    gPool6p3_pool3_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0460 : BasePool := (.leaf ⟨((-4105, 6440, -3160), (3944,
    -1015, -7192), (-5992, -5080, -2569)), 1, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0461 : BasePool := (.leaf ⟨((8063, 680, -1684), (-1000,
    -4735,
    -6700), (-1516, 6740, -4537)), 1, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0462 : BasePool := (.node gPool6p3_pool3_part_0460
    gPool6p3_pool3_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0463 : BasePool := (.leaf ⟨((-3335, 7540, 580), (-6964,
    -2815,
    -3448), (-2948, -1880, 7489)), 1, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0464 : BasePool := (.leaf ⟨((-5215, 3860, 5120), (3316,
    -4025,
    6412), (5488, 6100, 991)), 1, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0465 : BasePool := (.node gPool6p3_pool3_part_0463
    gPool6p3_pool3_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0466 : BasePool := (.node gPool6p3_pool3_part_0462
    gPool6p3_pool3_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0467 : BasePool := (.leaf ⟨((-4423, 6380, -2836), (1420,
    -2465, -7760), (-6836, -4640, 223)), 1, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0468 : BasePool := (.leaf ⟨((-1751, 6520, 4768), (4232,
    -3415,
    6224), (6880, 3760, -2615)), 1, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0469 : BasePool := (.node gPool6p3_pool3_part_0467
    gPool6p3_pool3_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0470 : BasePool := (.leaf ⟨((-1735, 7340, 3380), (6796,
    -545,
    4672), (4372, 3760, -5921)), 1, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0471 : BasePool := (.leaf ⟨((-5951, 3940, 4168), (-5732,
    -4295, -4124), (200, -5860, 5825)), 1, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0472 : BasePool := (.node gPool6p3_pool3_part_0470
    gPool6p3_pool3_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0473 : BasePool := (.node gPool6p3_pool3_part_0469
    gPool6p3_pool3_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0474 : BasePool := (.node gPool6p3_pool3_part_0466
    gPool6p3_pool3_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0475 : BasePool := (.node gPool6p3_pool3_part_0459
    gPool6p3_pool3_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0476 : BasePool := (.leaf ⟨((7895, -2440, -160), (904,
    3415,
    -7472), (2272, 7120, 3529)), 1,
    3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0477 : BasePool := (.leaf ⟨((-7801, -1420, -2332), (2668,
    -2465, -7424), (580, -7760, 2785)), 1, 3, 9,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0478 : BasePool := (.node gPool6p3_pool3_part_0476
    gPool6p3_pool3_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0479 : BasePool := (.leaf ⟨((385, -5240, -6380), (8216,
    -385,
    812), (-812, -6380, 5191)), 1, 3, 12,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0480 : BasePool := (.leaf ⟨((-6209, 5080, -1988), (5288,
    4865,
    -4084), (-1340, -4340, -6905)), 1, 3, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0481 : BasePool := (.node gPool6p3_pool3_part_0479
    gPool6p3_pool3_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0482 : BasePool := (.node gPool6p3_pool3_part_0478
    gPool6p3_pool3_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0483 : BasePool := (.leaf ⟨((-7777, -1540, 2336), (2020,
    -7865, 1540), (1936, 2020, 7777)),
    1, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0484 : BasePool := (.leaf ⟨((6217, -5120, -1856), (-5120,
    -4535, -4640), (1856, 4640, -6583)), 1,
    3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0485 : BasePool := (.node gPool6p3_pool3_part_0483
    gPool6p3_pool3_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0486 : BasePool := (.leaf ⟨((3199, -1160, -7532), (-4168,
    -7105, -676), (-6380, 4060, -3335)),
    1, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0487 : BasePool := (.leaf ⟨((-7585, -640, -3220), (784,
    -8225,
    -212), (-3188, -500, 7609)), 1, 3,
    18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0488 : BasePool := (.node gPool6p3_pool3_part_0486
    gPool6p3_pool3_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0489 : BasePool := (.node gPool6p3_pool3_part_0485
    gPool6p3_pool3_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0490 : BasePool := (.node gPool6p3_pool3_part_0482
    gPool6p3_pool3_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0491 : BasePool := (.leaf ⟨((7679, -472, 3020), (-1160,
    7105,
    4060), (-2828,
    -4196, 6535)), 1, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0492 : BasePool := (.leaf ⟨((-7511, -2552, 2320), (-1400,
    -2825, -7640), (3152,
    -7336, 2135)), 1, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0493 : BasePool := (.node gPool6p3_pool3_part_0491
    gPool6p3_pool3_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0494 : BasePool := (.leaf ⟨((-7423, 3464, 1100), (-1336,
    -4927, 6500),
    (3380, 5660, 4985)), 1, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0495 : BasePool := (.leaf ⟨((5825, 200, -5860), (-2792,
    -7169,
    -3020), (-5156,
    4108, -4985)), 1, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0496 : BasePool := (.node gPool6p3_pool3_part_0494
    gPool6p3_pool3_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0497 : BasePool := (.node gPool6p3_pool3_part_0493
    gPool6p3_pool3_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0498 : BasePool := (.leaf ⟨((7361, 3752, -220), (280, -65,
    8260),
    (3748, -7364, -185)), 1, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0499 : BasePool := (.leaf ⟨((-5335, -3520, 5240), (-6208,
    4169, -3520),
    (-1144, -6208, -5335)), 1, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0500 : BasePool := (.node gPool6p3_pool3_part_0498
    gPool6p3_pool3_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0501 : BasePool := (.leaf ⟨((2615, 80, -7840), (-3248,
    -7511,
    -1160), (-7136, 3448, -2345)), 1, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0502 : BasePool := (.leaf ⟨((-6815, 1120, 4540), (-3248,
    4639,
    -6020), (-3364, -6748, -3385)), 1, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0503 : BasePool := (.node gPool6p3_pool3_part_0501
    gPool6p3_pool3_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0504 : BasePool := (.node gPool6p3_pool3_part_0500
    gPool6p3_pool3_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0505 : BasePool := (.node gPool6p3_pool3_part_0497
    gPool6p3_pool3_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0506 : BasePool := (.node gPool6p3_pool3_part_0490
    gPool6p3_pool3_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0507 : BasePool := (.node gPool6p3_pool3_part_0475
    gPool6p3_pool3_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0508 : BasePool := (.node gPool6p3_pool3_part_0444
    gPool6p3_pool3_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0509 : BasePool := (.node gPool6p3_pool3_part_0381
    gPool6p3_pool3_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p3_pool3_part_0510 : BasePool := (.node gPool6p3_pool3_part_0254
    gPool6p3_pool3_part_0509)

/-- Generated certificate root. -/
noncomputable def pool3 : BasePool := gPool6p3_pool3_part_0510

theorem pool3_ok : poolValid 19 29 dirs19 dirs29 pool3 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
