/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p16 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool16` for the quad geo pool6p16 case. -/
noncomputable abbrev gPool6p16_pool16_part_0000 : BasePool := (.leaf ⟨((-3745, 640, -7340), (7360,
    -55, -3760), (-340, -8240, -545)), 4, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0001 : BasePool := (.leaf ⟨((-3415, -2960, -6920),
    (-2320,
    -6815,
    4060), (-7160, 3620, 1985)), 4, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0002 : BasePool := (.node gPool6p16_pool16_part_0000
    gPool6p16_pool16_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0003 : BasePool := (.leaf ⟨((1015, 8120, 1160), (-4760,
    1535,
    -6580), (-6680, 140, 4865)), 4, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0004 : BasePool := (.leaf ⟨((4985, -3020, 5860), (-1660,
    6535, 4780),
    (-6380, -4060, 3335)), 4, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0005 : BasePool := (.node gPool6p16_pool16_part_0003
    gPool6p16_pool16_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0006 : BasePool := (.node gPool6p16_pool16_part_0002
    gPool6p16_pool16_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0007 : BasePool := (.leaf ⟨((-2465, -2320, -7540), (7760,
    -2135, -1880), (-1420, -7640, 2815)), 4, 0, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0008 : BasePool := (.leaf ⟨((-2825, -7640, -1400),
    (-2360,
    -575, 7900), (-7400, 3100, -1985)), 1, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0009 : BasePool := (.node gPool6p16_pool16_part_0007
    gPool6p16_pool16_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0010 : BasePool := (.leaf ⟨((4535, 5120, 4640), (-640,
    -5215, 6380), (6880, -3860, -2465)), 1, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0011 : BasePool := (.leaf ⟨((-2135, -1880, -7760),
    (-7640,
    2815, 1420), (2320, 7540, -2465)), 1, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0012 : BasePool := (.node gPool6p16_pool16_part_0010
    gPool6p16_pool16_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0013 : BasePool := (.node gPool6p16_pool16_part_0009
    gPool6p16_pool16_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0014 : BasePool := (.node gPool6p16_pool16_part_0006
    gPool6p16_pool16_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0015 : BasePool := (.leaf ⟨((6815,
    -580, 4640), (4540, 2785, -6320), (-1120, 7760, 2615)), 1, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0016 : BasePool := (.leaf ⟨((3335, -4060,
    6380), (5620, -3335, -5060), (5060, 6380, 1415)), 1, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0017 : BasePool := (.node gPool6p16_pool16_part_0015
    gPool6p16_pool16_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0018 : BasePool := (.leaf ⟨((7615, 3160,
    580), (-2920, 6185, 4640), (1340, -4480, 6815)), 1, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0019 : BasePool := (.leaf ⟨((3265, 4900, 5800),
    (-1700, 6625, -4640), (-7400, 640, 3625)), 1, 0, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0020 : BasePool := (.node gPool6p16_pool16_part_0018
    gPool6p16_pool16_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0021 : BasePool := (.node gPool6p16_pool16_part_0017
    gPool6p16_pool16_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0022 : BasePool := (.leaf ⟨((-65, -6440,
    -5180), (-8120, 1015, -1160), (1540, 5080, -6335)), 1, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0023 : BasePool := (.leaf ⟨((-7105, 1160,
    4060), (-3640, 2345, -7040), (-2140, -7840, -1505)), 2, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0024 : BasePool := (.node gPool6p16_pool16_part_0022
    gPool6p16_pool16_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0025 : BasePool := (.leaf ⟨((-2815,
    3020, -7160), (5260, -4865, -4120), (-5720, -5960, -265)), 2, 0, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0026 : BasePool := (.leaf ⟨((3265, 6940,
    3080), (7580, -2785, -1760), (-440, 3520, -7465)), 2, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0027 : BasePool := (.node gPool6p16_pool16_part_0025
    gPool6p16_pool16_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0028 : BasePool := (.node gPool6p16_pool16_part_0024
    gPool6p16_pool16_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0029 : BasePool := (.node gPool6p16_pool16_part_0021
    gPool6p16_pool16_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0030 : BasePool := (.node gPool6p16_pool16_part_0014
    gPool6p16_pool16_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0031 : BasePool := (.leaf ⟨((-7265, -3940, -80), (1180,
    -2335, 7840), (-3760, 6880, 2615)), 3, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0032 : BasePool := (.leaf ⟨((5215, 5120, -3860), (-640,
    -4535, -6880), (-6380, 4640, -2465)), 3, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0033 : BasePool := (.node gPool6p16_pool16_part_0031
    gPool6p16_pool16_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0034 : BasePool := (.leaf ⟨((-385, -4280, -7060), (-5240,
    -5335, 3520), (-6380, 4640, -2465)), 3, 0, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0035 : BasePool := (.leaf ⟨((2015, -500, 8000), (500,
    -8225,
    -640), (8000, 640, -1975)), 3, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0036 : BasePool := (.node gPool6p16_pool16_part_0034
    gPool6p16_pool16_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0037 : BasePool := (.node gPool6p16_pool16_part_0033
    gPool6p16_pool16_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0038 : BasePool := (.leaf ⟨((2815, 5720, 5260), (-7160,
    -265, 4120), (3020, -5960, 4865)), 3, 0, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0039 : BasePool := (.leaf ⟨((-7865, 2540, -20), (2020,
    6215,
    -5060), (-1540, -4820, -6535)), 3, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0040 : BasePool := (.node gPool6p16_pool16_part_0038
    gPool6p16_pool16_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0041 : BasePool := (.leaf ⟨((4865, 6580, 1160), (-140,
    1535,
    -8120), (-6680, 4760, 1015)), 3, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0042 : BasePool := (.leaf ⟨((-8095, 1540, -640), (-1660,
    -7745, 2360), (-160, 2440, 7895)), 3, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0043 : BasePool := (.node gPool6p16_pool16_part_0041
    gPool6p16_pool16_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0044 : BasePool := (.node gPool6p16_pool16_part_0040
    gPool6p16_pool16_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0045 : BasePool := (.node gPool6p16_pool16_part_0037
    gPool6p16_pool16_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0046 : BasePool := (.leaf ⟨((2465, -4640, 6380), (3520,
    -5335, -5240), (7060, 4280, 385)),
    3, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0047 : BasePool := (.leaf ⟨((6335, -5180, 1160), (-1540,
    -65, 8120), (-5080, -6440, -1015)), 3, 0,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0048 : BasePool := (.node gPool6p16_pool16_part_0046
    gPool6p16_pool16_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0049 : BasePool := (.leaf ⟨((-4025, 3140, -6500), (-3860,
    -7225, -1100), (-6100, 2500, 4985)), 3,
    0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0050 : BasePool := (.leaf ⟨((-4225, 3640, -6100), (2360,
    -5975, -5200), (-6700, -4400, 2015)), 3, 0,
    16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0051 : BasePool := (.node gPool6p16_pool16_part_0049
    gPool6p16_pool16_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0052 : BasePool := (.node gPool6p16_pool16_part_0048
    gPool6p16_pool16_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0053 : BasePool := (.leaf ⟨((1735, 1700, 7900), (-6100,
    5575, 140), (-5300, -5860,
    2425)), 3, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0054 : BasePool := (.leaf ⟨((-8135, 1460, 20), (-580,
    -3335,
    7540), (1340, 7420, 3385)), 4,
    0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0055 : BasePool := (.node gPool6p16_pool16_part_0053
    gPool6p16_pool16_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0056 : BasePool := (.leaf ⟨((5975, -2360, 5200), (-3640,
    4225, 6100), (-4400, -6700, 2015)),
    4, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0057 : BasePool := (.leaf ⟨((5855, 3760, -4460), (-1040,
    -5545, -6040), (-5740, 4840, -3455)), 4,
    0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0058 : BasePool := (.node gPool6p16_pool16_part_0056
    gPool6p16_pool16_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0059 : BasePool := (.node gPool6p16_pool16_part_0055
    gPool6p16_pool16_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0060 : BasePool := (.node gPool6p16_pool16_part_0052
    gPool6p16_pool16_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0061 : BasePool := (.node gPool6p16_pool16_part_0045
    gPool6p16_pool16_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0062 : BasePool := (.node gPool6p16_pool16_part_0030
    gPool6p16_pool16_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0063 : BasePool := (.leaf ⟨((6525, 4950, 1110), (5046,
    -6147,
    -2250), (-522, 2454, -7875)), 0, 1, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0064 : BasePool := (.leaf ⟨((1341, 6138, 5370), (-5862,
    4509, -3690),
    (-5670, -3210, 5085)), 0, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0065 : BasePool := (.node gPool6p16_pool16_part_0063
    gPool6p16_pool16_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0066 : BasePool := (.leaf ⟨((2925, 7650, -1110), (7314,
    -3123,
    -2250), (-2502, -186, -7875)), 0, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0067 : BasePool := (.leaf ⟨((-1053, -354, -8190), (-7650,
    -2925,
    1110), (-2946, 7722, 45)), 0, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0068 : BasePool := (.node gPool6p16_pool16_part_0066
    gPool6p16_pool16_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0069 : BasePool := (.node gPool6p16_pool16_part_0065
    gPool6p16_pool16_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0070 : BasePool := (.leaf ⟨((819, 8130, 1242), (4050,
    -1485, 7050), (7158, -90, -4131)), 0, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0071 : BasePool := (.leaf ⟨((3837, -2250, 6966), (666,
    -7725,
    -2862), (7290, 1890, -3405)), 0, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0072 : BasePool := (.node gPool6p16_pool16_part_0070
    gPool6p16_pool16_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0073 : BasePool := (.leaf ⟨((5235, -1530, 6210), (-5274,
    3507, 5310), (-3618, -7326, 1245)), 0, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0074 : BasePool := (.leaf ⟨((-2205, -3210, -7290), (234,
    -7587,
    3270), (-7962, 666, 2115)), 0, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0075 : BasePool := (.node gPool6p16_pool16_part_0073
    gPool6p16_pool16_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0076 : BasePool := (.node gPool6p16_pool16_part_0072
    gPool6p16_pool16_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0077 : BasePool := (.node gPool6p16_pool16_part_0069
    gPool6p16_pool16_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0078 : BasePool := (.leaf ⟨((-7725, -2250,
    1890), (-666, -3837, -7290), (2862, -6966, 3405)), 0, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0079 : BasePool := (.leaf ⟨((-2973, -7686,
    -630), (-630, 915, -8190), (7686, -2898, -915)), 0, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0080 : BasePool := (.node gPool6p16_pool16_part_0078
    gPool6p16_pool16_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0081 : BasePool := (.leaf ⟨((1725, 4950,
    6390), (4554, 4803, -4950), (-6678, 4554, -1725)), 0, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0082 : BasePool := (.leaf ⟨((-4365, 3270,
    -6210), (6534, 4563, -2190), (2562, -6066, -4995)), 0, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0083 : BasePool := (.node gPool6p16_pool16_part_0081
    gPool6p16_pool16_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0084 : BasePool := (.node gPool6p16_pool16_part_0080
    gPool6p16_pool16_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0085 : BasePool := (.leaf ⟨((7347, -846, 3690), (-990,
    -8205, 90), (3654, -522, -7395)), 0, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0086 : BasePool := (.leaf ⟨((6525,
    -4350, 2610), (-1854, -6003, -5370), (4722, 3654, -5715)), 0, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0087 : BasePool := (.node gPool6p16_pool16_part_0085
    gPool6p16_pool16_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0088 : BasePool := (.leaf ⟨((-5235, -270, 6390), (5886,
    3027, 4950), (-2502, 7686, -1725)), 0, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0089 : BasePool := (.leaf ⟨((6525, 4626, -2082), (-4350,
    3357, -6174), (-2610, 5970, 5085)), 0, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0090 : BasePool := (.node gPool6p16_pool16_part_0088
    gPool6p16_pool16_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0091 : BasePool := (.node gPool6p16_pool16_part_0087
    gPool6p16_pool16_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0092 : BasePool := (.node gPool6p16_pool16_part_0084
    gPool6p16_pool16_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0093 : BasePool := (.node gPool6p16_pool16_part_0077
    gPool6p16_pool16_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0094 : BasePool := (.leaf ⟨((-7965, -2190, -270), (270,
    -1971, 8022), (-2190, 7722, 1971)),
    0, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0095 : BasePool := (.leaf ⟨((-6525, 3102, -4014), (-2610,
    3555, 6990), (4350, 6786, -1827)), 0, 5,
    11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0096 : BasePool := (.node gPool6p16_pool16_part_0094
    gPool6p16_pool16_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0097 : BasePool := (.leaf ⟨((-7395, -522, 3654), (90,
    -8205,
    -990), (3690, -846, 7347)), 0, 5,
    13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0098 : BasePool := (.leaf ⟨((-4995, 4614, -4698), (4410,
    6723, 1914), (4890, -1350, -6525)), 0, 5, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0099 : BasePool := (.node gPool6p16_pool16_part_0097
    gPool6p16_pool16_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0100 : BasePool := (.node gPool6p16_pool16_part_0096
    gPool6p16_pool16_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0101 : BasePool := (.leaf ⟨((-5715, -5706, -1758),
    (-2730,
    333, 7794), (-5310, 5970, -2115)),
    0, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0102 : BasePool := (.leaf ⟨((-6525, 1854, -4722), (4350,
    6003, -3654), (2610, -5370, -5715)), 0,
    6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0103 : BasePool := (.node gPool6p16_pool16_part_0101
    gPool6p16_pool16_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0104 : BasePool := (.leaf ⟨((5715, -5370, 2610), (-3510,
    -99, 7482), (-4830, -6282, -2349)),
    0, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0105 : BasePool := (.leaf ⟨((1725, 126, 8082), (7650,
    2643,
    -1674), (-2610, 7830, 435)), 0, 6, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0106 : BasePool := (.node gPool6p16_pool16_part_0104
    gPool6p16_pool16_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0107 : BasePool := (.node gPool6p16_pool16_part_0103
    gPool6p16_pool16_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0108 : BasePool := (.node gPool6p16_pool16_part_0100
    gPool6p16_pool16_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0109 : BasePool := (.leaf ⟨((-7875, -186, -2502), (2250,
    3123, -7314), (1110, -7650,
    -2925)), 0, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0110 : BasePool := (.leaf ⟨((-6045, -5382, -1674),
    (-4410,
    6045, -3510), (3510, -1674,
    -7293)), 0, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0111 : BasePool := (.node gPool6p16_pool16_part_0109
    gPool6p16_pool16_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0112 : BasePool := (.leaf ⟨((1735, -1700, 7900), (6100,
    5575, -140), (-5300, 5860,
    2425)), 1, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0113 : BasePool := (.leaf ⟨((-2015, -1760, -7820),
    (-2720,
    7735, -1040), (7540, 2320,
    -2465)), 1, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0114 : BasePool := (.node gPool6p16_pool16_part_0112
    gPool6p16_pool16_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0115 : BasePool := (.node gPool6p16_pool16_part_0111
    gPool6p16_pool16_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0116 : BasePool := (.leaf ⟨((6185, -5440, 680), (-2720,
    -3935, -6740),
    (4760, 4820, -4735)), 1, 0, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0117 : BasePool := (.leaf ⟨((4105, -440, 7160), (3160,
    -7295, -2260), (6440,
    3860, -3455)), 2, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0118 : BasePool := (.node gPool6p16_pool16_part_0116
    gPool6p16_pool16_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0119 : BasePool := (.leaf ⟨((3335, -4780, 5860), (-4060,
    -6535, -3020),
    (6380, -1660, -4985)), 2, 0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0120 : BasePool := (.leaf ⟨((-3335, -5060, -5620), (6380,
    1415, -5060),
    (4060, -6380, 3335)), 2, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0121 : BasePool := (.node gPool6p16_pool16_part_0119
    gPool6p16_pool16_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0122 : BasePool := (.node gPool6p16_pool16_part_0118
    gPool6p16_pool16_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0123 : BasePool := (.node gPool6p16_pool16_part_0115
    gPool6p16_pool16_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0124 : BasePool := (.node gPool6p16_pool16_part_0108
    gPool6p16_pool16_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0125 : BasePool := (.node gPool6p16_pool16_part_0093
    gPool6p16_pool16_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0126 : BasePool := (.node gPool6p16_pool16_part_0062
    gPool6p16_pool16_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0127 : BasePool := (.leaf ⟨((7175, -3500, -2140), (-4100,
    -6265, -3500), (-140, 4100, -7175)), 3, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0128 : BasePool := (.leaf ⟨((6185, 160, 5480), (-5120,
    -2785, 5860), (1960, -7780, -1985)), 3, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0129 : BasePool := (.node gPool6p16_pool16_part_0127
    gPool6p16_pool16_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0130 : BasePool := (.leaf ⟨((7347, -3654, 990), (3690,
    7395,
    -90), (-846, 522, 8205)), 0, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0131 : BasePool := (.leaf ⟨((3,
    5454, 6210), (-1890, -6045, 5310), (8046, -1422, 1245)), 0, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0132 : BasePool := (.node gPool6p16_pool16_part_0130
    gPool6p16_pool16_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0133 : BasePool := (.node gPool6p16_pool16_part_0129
    gPool6p16_pool16_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0134 : BasePool := (.leaf ⟨((5085, -270, 6510), (834,
    -8163,
    -990), (6462, 1266, -4995)), 0, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0135 : BasePool := (.leaf ⟨((2349,
    7482, 2610), (-4518, 3501, -5970), (-6510, 270, 5085)), 0, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0136 : BasePool := (.node gPool6p16_pool16_part_0134
    gPool6p16_pool16_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0137 : BasePool := (.leaf ⟨((8163,
    834, -990), (-270, -5085, -6510), (-1266, 6462, -4995)), 0, 1, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0138 : BasePool := (.leaf ⟨((-4995, 1590,
    -6390), (-3654, 6003, 4350), (5478, 5454, -2925)), 0, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0139 : BasePool := (.node gPool6p16_pool16_part_0137
    gPool6p16_pool16_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0140 : BasePool := (.node gPool6p16_pool16_part_0136
    gPool6p16_pool16_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0141 : BasePool := (.node gPool6p16_pool16_part_0133
    gPool6p16_pool16_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0142 : BasePool := (.leaf ⟨((7101, -2682, 3270), (4182,
    3501, -6210), (630, 6990, 4365)), 0, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0143 : BasePool := (.leaf ⟨((4995, -2190, 6210), (6066,
    4563, -3270), (-2562, 6534, 4365)), 0, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0144 : BasePool := (.node gPool6p16_pool16_part_0142
    gPool6p16_pool16_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0145 : BasePool := (.leaf ⟨((-963, -5634, -5970), (-8130,
    1485, -90), (1134, 5862, -5715)), 0, 1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0146 : BasePool := (.leaf ⟨((-8259, -162, -270), (162,
    3891,
    -7290), (270, -7290, -3885)), 0, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0147 : BasePool := (.node gPool6p16_pool16_part_0145
    gPool6p16_pool16_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0148 : BasePool := (.node gPool6p16_pool16_part_0144
    gPool6p16_pool16_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0149 : BasePool := (.leaf ⟨((7875, 1890, -1650), (-2238,
    2835, -7434), (-1134, 7530, 3213)), 0, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0150 : BasePool := (.leaf ⟨((5235, 6210, 1530), (-3618,
    1245, 7326), (5274, -5310, 3507)), 0, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0151 : BasePool := (.node gPool6p16_pool16_part_0149
    gPool6p16_pool16_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0152 : BasePool := (.leaf ⟨((-6579, -1110, 4878), (3690,
    4365, 5970), (-3378, 6930, -2979)), 0, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0153 : BasePool := (.leaf ⟨((189, 7530, 3402), (-4230,
    -2835, 6510), (7098, -1890, 3789)), 0, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0154 : BasePool := (.node gPool6p16_pool16_part_0152
    gPool6p16_pool16_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0155 : BasePool := (.node gPool6p16_pool16_part_0151
    gPool6p16_pool16_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0156 : BasePool := (.node gPool6p16_pool16_part_0148
    gPool6p16_pool16_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0157 : BasePool := (.node gPool6p16_pool16_part_0141
    gPool6p16_pool16_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0158 : BasePool := (.leaf ⟨((7395, 90, -3690), (522,
    -8205,
    846), (-3654, -990, -7347)), 0,
    2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0159 : BasePool := (.leaf ⟨((435, 2610, 7830), (1278,
    7725,
    -2646), (-8154, 1350, 3)), 0, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0160 : BasePool := (.node gPool6p16_pool16_part_0158
    gPool6p16_pool16_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0161 : BasePool := (.leaf ⟨((-3507, -5310, 5274), (7326,
    -1245, 3618), (-1530, 6210, 5235)), 0, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0162 : BasePool := (.leaf ⟨((-7101, -630, 4182), (3270,
    4365, 6210), (-2682, 6990, -3501)), 0, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0163 : BasePool := (.node gPool6p16_pool16_part_0161
    gPool6p16_pool16_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0164 : BasePool := (.node gPool6p16_pool16_part_0160
    gPool6p16_pool16_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0165 : BasePool := (.leaf ⟨((4995, 6210, -2190), (-2562,
    4365, 6534), (6066, -3270, 4563)), 0, 2,
    19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0166 : BasePool := (.leaf ⟨((-2349, -6510, -4518), (2610,
    -5085, 5970), (-7482, 270, 3501)), 0, 3, 2,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0167 : BasePool := (.node gPool6p16_pool16_part_0165
    gPool6p16_pool16_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0168 : BasePool := (.leaf ⟨((7395, 2610, -2610), (-2898,
    7725, -486), (2286, 1350, 7827)), 0, 3, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0169 : BasePool := (.leaf ⟨((5571, 3870, 4722), (5970,
    -2115, -5310), (-1278, 6990, -4221)), 0, 3, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0170 : BasePool := (.node gPool6p16_pool16_part_0168
    gPool6p16_pool16_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0171 : BasePool := (.node gPool6p16_pool16_part_0167
    gPool6p16_pool16_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0172 : BasePool := (.node gPool6p16_pool16_part_0164
    gPool6p16_pool16_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0173 : BasePool := (.leaf ⟨((4269, -4950, 5058), (6390,
    5235, -270), (-3042, 4050,
    6531)), 0, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0174 : BasePool := (.leaf ⟨((-3789, -7098, -1890), (3402,
    189, -7530), (6510, -4230,
    2835)), 0, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0175 : BasePool := (.node gPool6p16_pool16_part_0173
    gPool6p16_pool16_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0176 : BasePool := (.leaf ⟨((6237, -2466, -4830), (-1650,
    -7875, 1890), (-5166,
    -462, -6435)), 0, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0177 : BasePool := (.leaf ⟨((-6381, 1758, -4950), (4158,
    -3069, -6450), (-3210,
    -7470, 1485)), 0, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0178 : BasePool := (.node gPool6p16_pool16_part_0176
    gPool6p16_pool16_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0179 : BasePool := (.node gPool6p16_pool16_part_0175
    gPool6p16_pool16_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0180 : BasePool := (.leaf ⟨((-2211, -7902, -990), (-5202,
    2211,
    -6030), (6030, -990, -5565)), 0, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0181 : BasePool := (.leaf ⟨((1827, 7914, -1530), (-7830,
    2115,
    1590), (1914, 1098, 7965)), 0, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0182 : BasePool := (.node gPool6p16_pool16_part_0180
    gPool6p16_pool16_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0183 : BasePool := (.leaf ⟨((6147, -5046, 2250), (-4950,
    -6525, -1110), (2454, -522, -7875)), 0, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0184 : BasePool := (.leaf ⟨((99, -6282, -5370), (-7482,
    -2349,
    2610), (-3510, 4830, -5715)), 0, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0185 : BasePool := (.node gPool6p16_pool16_part_0183
    gPool6p16_pool16_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0186 : BasePool := (.node gPool6p16_pool16_part_0182
    gPool6p16_pool16_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0187 : BasePool := (.node gPool6p16_pool16_part_0179
    gPool6p16_pool16_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0188 : BasePool := (.node gPool6p16_pool16_part_0172
    gPool6p16_pool16_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0189 : BasePool := (.node gPool6p16_pool16_part_0157
    gPool6p16_pool16_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0190 : BasePool := (.leaf ⟨((2157, 7974, 270), (3690,
    -1245,
    7290), (7074, -1782, -3885)), 0, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0191 : BasePool := (.leaf ⟨((4269, 5058, 4950), (-3042,
    6531, -4050), (-6390, 270, 5235)), 0, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0192 : BasePool := (.node gPool6p16_pool16_part_0190
    gPool6p16_pool16_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0193 : BasePool := (.leaf ⟨((2835, 2670, 7290), (3006,
    -7533, 1590), (7158, 2106, -3555)), 0, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0194 : BasePool := (.leaf ⟨((4269,
    5058, -4950), (-3042, 6531, 4050), (6390, -270, 5235)), 0, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0195 : BasePool := (.node gPool6p16_pool16_part_0193
    gPool6p16_pool16_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0196 : BasePool := (.node gPool6p16_pool16_part_0192
    gPool6p16_pool16_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0197 : BasePool := (.leaf ⟨((-6867, -1494, 4350), (3210,
    -7155, 2610), (3294, 3858, 6525)), 0, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0198 : BasePool := (.leaf ⟨((6525, 4350, -2610), (3294,
    -6867, -3210), (-3858, 1494, -7155)), 0, 4, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0199 : BasePool := (.node gPool6p16_pool16_part_0197
    gPool6p16_pool16_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0200 : BasePool := (.leaf ⟨((819, 7158, 4050), (-1242,
    4131,
    -7050), (-8130, 90, 1485)), 0, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0201 : BasePool := (.leaf ⟨((-5565, -4230, 4410), (-4410,
    6909, 1062), (-4230, -1638, -6909)), 0, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0202 : BasePool := (.node gPool6p16_pool16_part_0200
    gPool6p16_pool16_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0203 : BasePool := (.node gPool6p16_pool16_part_0199
    gPool6p16_pool16_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0204 : BasePool := (.node gPool6p16_pool16_part_0196
    gPool6p16_pool16_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0205 : BasePool := (.leaf ⟨((7725, 2898, -486), (2610,
    -7395, -2610), (-1350, 2286, -7827)), 0, 5,
    4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0206 : BasePool := (.leaf ⟨((2205, 234, 7962), (3210,
    -7587,
    -666), (7290, 3270, -2115)), 0, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0207 : BasePool := (.node gPool6p16_pool16_part_0205
    gPool6p16_pool16_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0208 : BasePool := (.leaf ⟨((-7875, 2454, 522), (2250,
    6147,
    5046), (1110, 4950, -6525)), 0, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0209 : BasePool := (.leaf ⟨((-3555, -6282, -4026), (1590,
    -4995, 6390), (-7290, 1974, 3357)), 0, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0210 : BasePool := (.node gPool6p16_pool16_part_0208
    gPool6p16_pool16_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0211 : BasePool := (.node gPool6p16_pool16_part_0207
    gPool6p16_pool16_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0212 : BasePool := (.leaf ⟨((6525, -4698, -1914), (1110,
    4365, -6930), (4950, 5214, 4077)), 0, 5,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0213 : BasePool := (.leaf ⟨((5085, 6462, -834), (6510,
    -4995, 990), (270, -1266, -8163)), 0, 5, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0214 : BasePool := (.node gPool6p16_pool16_part_0212
    gPool6p16_pool16_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0215 : BasePool := (.leaf ⟨((-435, 7290, 3870), (7830,
    -861,
    2502), (2610, 3798, -6861)), 0, 5, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0216 : BasePool := (.leaf ⟨((-3885, -7074, -1782), (-270,
    2157, -7974), (7290, -3690, -1245)), 0, 5, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0217 : BasePool := (.node gPool6p16_pool16_part_0215
    gPool6p16_pool16_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0218 : BasePool := (.node gPool6p16_pool16_part_0214
    gPool6p16_pool16_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0219 : BasePool := (.node gPool6p16_pool16_part_0211
    gPool6p16_pool16_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0220 : BasePool := (.node gPool6p16_pool16_part_0204
    gPool6p16_pool16_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0221 : BasePool := (.leaf ⟨((-7395, 3654, 522), (90,
    1347,
    -8154), (-3690,
    -7290, -1245)), 0, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0222 : BasePool := (.leaf ⟨((-6045, -3114, 4698), (4410,
    1677, 6786), (-3510, 7470,
    435)), 0, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0223 : BasePool := (.node gPool6p16_pool16_part_0221
    gPool6p16_pool16_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0224 : BasePool := (.leaf ⟨((-7725, 2934, -162), (2250,
    5613, -5634), (-1890, -5310,
    -6045)), 0, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0225 : BasePool := (.leaf ⟨((4365, -5046, 4878), (630,
    6003,
    5646), (-6990, -2610, 3555)),
    0, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0226 : BasePool := (.node gPool6p16_pool16_part_0224
    gPool6p16_pool16_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0227 : BasePool := (.node gPool6p16_pool16_part_0223
    gPool6p16_pool16_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0228 : BasePool := (.leaf ⟨((915, 6174, 5418), (6930,
    -3507,
    2826), (4410, 4230,
    -5565)), 0, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0229 : BasePool := (.leaf ⟨((6435, 4410, -2730), (2730,
    819,
    7758), (4410, -6942, -819)),
    0, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0230 : BasePool := (.node gPool6p16_pool16_part_0228
    gPool6p16_pool16_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0231 : BasePool := (.leaf ⟨((6525, -522, 5046), (1110,
    -7875, -2250), (4950, 2454, -6147)),
    0, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0232 : BasePool := (.leaf ⟨((6525, 5046, 522), (1350,
    -2547,
    7746), (4890, -6030, -2835)), 0, 6, 7,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0233 : BasePool := (.node gPool6p16_pool16_part_0231
    gPool6p16_pool16_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0234 : BasePool := (.node gPool6p16_pool16_part_0230
    gPool6p16_pool16_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0235 : BasePool := (.node gPool6p16_pool16_part_0227
    gPool6p16_pool16_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0236 : BasePool := (.leaf ⟨((-6045, -5634, 162), (5310,
    -5613, 2934), (-1890, 2250,
    7725)), 0, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0237 : BasePool := (.leaf ⟨((-7965, 2178, -354), (2190,
    7965, -270), (270, -354, -8253)),
    0, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0238 : BasePool := (.node gPool6p16_pool16_part_0236
    gPool6p16_pool16_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0239 : BasePool := (.leaf ⟨((-1485, -5862, -5634), (-90,
    -5715, 5970), (-8130, 1134,
    963)), 0, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0240 : BasePool := (.leaf ⟨((4365, 6210, 3270), (-6990,
    3501, 2682), (630, -4182, 7101)),
    0, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0241 : BasePool := (.node gPool6p16_pool16_part_0239
    gPool6p16_pool16_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0242 : BasePool := (.node gPool6p16_pool16_part_0238
    gPool6p16_pool16_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0243 : BasePool := (.leaf ⟨((5085, -5670, 3210), (5370,
    1341, -6138), (3690, 5862,
    4509)), 0, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0244 : BasePool := (.leaf ⟨((4365, -630, 6990), (-3270,
    7101, 2682), (-6210, -4182,
    3501)), 0, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0245 : BasePool := (.node gPool6p16_pool16_part_0243
    gPool6p16_pool16_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0246 : BasePool := (.leaf ⟨((-7875, -2466, -462), (-1650,
    6237, -5166), (1890,
    -4830, -6435)), 0, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0247 : BasePool := (.leaf ⟨((-7395, -3654, 522), (-3690,
    7347, -846), (-90, -990,
    -8205)), 0, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0248 : BasePool := (.node gPool6p16_pool16_part_0246
    gPool6p16_pool16_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0249 : BasePool := (.node gPool6p16_pool16_part_0245
    gPool6p16_pool16_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0250 : BasePool := (.node gPool6p16_pool16_part_0242
    gPool6p16_pool16_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0251 : BasePool := (.node gPool6p16_pool16_part_0235
    gPool6p16_pool16_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0252 : BasePool := (.node gPool6p16_pool16_part_0220
    gPool6p16_pool16_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0253 : BasePool := (.node gPool6p16_pool16_part_0189
    gPool6p16_pool16_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0254 : BasePool := (.node gPool6p16_pool16_part_0126
    gPool6p16_pool16_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0255 : BasePool := (.leaf ⟨((-2835, -7758, 294), (-6510,
    2205, -4590), (4230, -1806, -6867)), 0, 6, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0256 : BasePool := (.leaf ⟨((3655, 2260, 7060), (-4540,
    6905, 140), (-5860, -3940, 4295)), 1, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0257 : BasePool := (.node gPool6p16_pool16_part_0255
    gPool6p16_pool16_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0258 : BasePool := (.leaf ⟨((2465, 1420, 7760), (7540,
    -2815, -1880), (2320, 7640, -2135)), 3, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0259 : BasePool := (.leaf ⟨((-3357, 1974, -7290), (6390,
    4995, -1590), (4026, -6282, -3555)), 0, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0260 : BasePool := (.node gPool6p16_pool16_part_0258
    gPool6p16_pool16_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0261 : BasePool := (.node gPool6p16_pool16_part_0257
    gPool6p16_pool16_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0262 : BasePool := (.leaf ⟨((3123, 3114, 6990), (4890,
    4995,
    -4410), (-5886, 5802, 45)), 0, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0263 : BasePool := (.leaf ⟨((3555, 7290, 1590), (4026,
    -3357, 6390), (6282, -1974, -4995)), 0, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0264 : BasePool := (.node gPool6p16_pool16_part_0262
    gPool6p16_pool16_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0265 : BasePool := (.leaf ⟨((7533, -3006, 1590), (-2670,
    -2835, 7290), (-2106, -7158, -3555)), 0, 1, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0266 : BasePool := (.leaf ⟨((3213, 7434, -1650), (7530,
    -2835, 1890), (1134, -2238, -7875)), 0, 1, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0267 : BasePool := (.node gPool6p16_pool16_part_0265
    gPool6p16_pool16_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0268 : BasePool := (.node gPool6p16_pool16_part_0264
    gPool6p16_pool16_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0269 : BasePool := (.node gPool6p16_pool16_part_0261
    gPool6p16_pool16_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0270 : BasePool := (.leaf ⟨((2835, -1890, 7530), (-2238,
    -7875, -1134), (7434, -1650,
    -3213)), 0, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0271 : BasePool := (.leaf ⟨((-8109, 1530, -462), (1590,
    7965, -1530), (162, -1590,
    -8109)), 0, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0272 : BasePool := (.node gPool6p16_pool16_part_0270
    gPool6p16_pool16_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0273 : BasePool := (.leaf ⟨((-1485, -2190, -7830), (7902,
    1485, -1914), (1914,
    -7830, 1827)), 0, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0274 : BasePool := (.leaf ⟨((2835, 7290, -2670), (7158,
    -3555, -2106), (-3006,
    -1590, -7533)), 0, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0275 : BasePool := (.node gPool6p16_pool16_part_0273
    gPool6p16_pool16_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0276 : BasePool := (.node gPool6p16_pool16_part_0272
    gPool6p16_pool16_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0277 : BasePool := (.leaf ⟨((6237, 1650, 5166), (2466,
    -7875,
    -462), (4830, 1890, -6435)), 0, 2, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0278 : BasePool := (.leaf ⟨((-6093, -3870, -4026),
    (-3426,
    -2115,
    7218), (-4410, 6990, -45)), 0, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0279 : BasePool := (.node gPool6p16_pool16_part_0277
    gPool6p16_pool16_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0280 : BasePool := (.leaf ⟨((6147, 4950, 2454), (5046,
    -6525,
    522), (2250, 1110, -7875)), 0, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0281 : BasePool := (.leaf ⟨((3069, 7470, 1758), (6450,
    -1485, -4950),
    (-4158, 3210, -6381)), 0, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0282 : BasePool := (.node gPool6p16_pool16_part_0280
    gPool6p16_pool16_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0283 : BasePool := (.node gPool6p16_pool16_part_0279
    gPool6p16_pool16_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0284 : BasePool := (.node gPool6p16_pool16_part_0276
    gPool6p16_pool16_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0285 : BasePool := (.node gPool6p16_pool16_part_0269
    gPool6p16_pool16_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0286 : BasePool := (.leaf ⟨((3069, 6450,
    4158), (-7470, 1485, 3210), (1758, -4950, 6381)), 0, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0287 : BasePool := (.leaf ⟨((5565, 4410, 4230),
    (-5418, 915, 6174), (2826, -6930, 3507)), 0, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0288 : BasePool := (.node gPool6p16_pool16_part_0286
    gPool6p16_pool16_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0289 : BasePool := (.leaf ⟨((-7395, 3690, -90),
    (-522, -1245, -8154), (-3654, -7290, 1347)), 0, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0290 : BasePool := (.leaf ⟨((-2547, -7470, -2454),
    (-2946, -1485, 7578), (-7290, 3210, -2205)), 0, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0291 : BasePool := (.node gPool6p16_pool16_part_0289
    gPool6p16_pool16_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0292 : BasePool := (.node gPool6p16_pool16_part_0288
    gPool6p16_pool16_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0293 : BasePool := (.leaf ⟨((-1971,
    -270, -8022), (2190, -7965, -270), (-7722, -2190, 1971)), 0, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0294 : BasePool := (.leaf ⟨((-7395, 2610,
    2610), (2898, 7725, 486), (-2286, 1350, -7827)), 0, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0295 : BasePool := (.node gPool6p16_pool16_part_0293
    gPool6p16_pool16_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0296 : BasePool := (.leaf ⟨((-7395, 2610,
    2610), (-2142, 1725, -7794), (-3006, -7650, -867)), 0, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0297 : BasePool := (.leaf ⟨((2349, 7830, 1218),
    (-3270, 2115, -7290), (-7218, 1590, 3699)), 0, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0298 : BasePool := (.node gPool6p16_pool16_part_0296
    gPool6p16_pool16_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0299 : BasePool := (.node gPool6p16_pool16_part_0295
    gPool6p16_pool16_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0300 : BasePool := (.node gPool6p16_pool16_part_0292
    gPool6p16_pool16_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0301 : BasePool := (.leaf ⟨((7389, -2730, -2502), (-90,
    -5715, 5970), (-3702, -5310, -5139)), 0, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0302 : BasePool := (.leaf ⟨((-3501, -6210, -4182),
    (-6990,
    4365, -630), (2682, 3270, -7101)), 0, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0303 : BasePool := (.node gPool6p16_pool16_part_0301
    gPool6p16_pool16_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0304 : BasePool := (.leaf ⟨((-6003, 2610, -5046), (5646,
    3555, -4878), (630, -6990, -4365)), 0, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0305 : BasePool := (.leaf ⟨((-1683, -6510, -4806), (594,
    -4995, 6558), (-8070, 990, 1485)), 0, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0306 : BasePool := (.node gPool6p16_pool16_part_0304
    gPool6p16_pool16_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0307 : BasePool := (.node gPool6p16_pool16_part_0303
    gPool6p16_pool16_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0308 : BasePool := (.leaf ⟨((6723, -4410, -1914), (-4614,
    -4995, -4698), (1350, 4890, -6525)), 0,
    3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0309 : BasePool := (.leaf ⟨((-1485, -990, -8070), (6558,
    -4995, -594), (-4806, -6510, 1683)), 0, 3,
    20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0310 : BasePool := (.node gPool6p16_pool16_part_0308
    gPool6p16_pool16_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0311 : BasePool := (.leaf ⟨((-7587, -234, -3270), (-3210,
    2205, 7290), (666, 7962, -2115)), 0,
    4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0312 : BasePool := (.leaf ⟨((99, -7482, -3510), (6282,
    2349,
    -4830), (5370, -2610, 5715)), 0, 4, 2,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0313 : BasePool := (.node gPool6p16_pool16_part_0311
    gPool6p16_pool16_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0314 : BasePool := (.node gPool6p16_pool16_part_0310
    gPool6p16_pool16_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0315 : BasePool := (.node gPool6p16_pool16_part_0307
    gPool6p16_pool16_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0316 : BasePool := (.node gPool6p16_pool16_part_0300
    gPool6p16_pool16_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0317 : BasePool := (.node gPool6p16_pool16_part_0285
    gPool6p16_pool16_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0318 : BasePool := (.leaf ⟨((-3507, -5274, -5310), (1530,
    5235,
    -6210), (7326, -3618, -1245)), 0, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0319 : BasePool := (.leaf ⟨((7965, -270, -2190), (354,
    8253,
    270),
    (2178, -354, 7965)), 0, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0320 : BasePool := (.node gPool6p16_pool16_part_0318
    gPool6p16_pool16_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0321 : BasePool := (.leaf ⟨((4749, 5418, -4050), (-2682,
    6051, 4950),
    (6210, -1530, 5235)), 0, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0322 : BasePool := (.leaf ⟨((1347, 8154, 90), (7290,
    -1245,
    3690), (3654,
    -522, -7395)), 0, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0323 : BasePool := (.node gPool6p16_pool16_part_0321
    gPool6p16_pool16_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0324 : BasePool := (.node gPool6p16_pool16_part_0320
    gPool6p16_pool16_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0325 : BasePool := (.leaf ⟨((5613, 666, -6030), (-90,
    -8205,
    -990),
    (-6066, 738, -5565)), 0, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0326 : BasePool := (.leaf ⟨((-4851, -1782, -6450), (6618,
    -99, -4950), (990,
    -8070, 1485)), 0, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0327 : BasePool := (.node gPool6p16_pool16_part_0325
    gPool6p16_pool16_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0328 : BasePool := (.leaf ⟨((-1677, -3114, -7470),
    (-4410,
    -6045, 3510),
    (-6786, 4698, -435)), 0, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0329 : BasePool := (.leaf ⟨((-3555, 4026, -6282), (-7290,
    -3357, 1974),
    (-1590, 6390, 4995)), 0, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0330 : BasePool := (.node gPool6p16_pool16_part_0328
    gPool6p16_pool16_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0331 : BasePool := (.node gPool6p16_pool16_part_0327
    gPool6p16_pool16_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0332 : BasePool := (.node gPool6p16_pool16_part_0324
    gPool6p16_pool16_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0333 : BasePool := (.leaf ⟨((-5085, -6510, 270),
    (-2610, 2349, 7482), (-5970, 4518, -3501)), 0, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0334 : BasePool := (.leaf ⟨((2925, 7314, 2502), (-7650,
    3123, -186), (-1110, -2250, 7875)), 0, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0335 : BasePool := (.node gPool6p16_pool16_part_0333
    gPool6p16_pool16_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0336 : BasePool := (.leaf ⟨((-6525, -522, -5046),
    (-4890, 2835, 6030), (1350, 7746, -2547)), 0, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0337 : BasePool := (.leaf ⟨((-7725, 162, -2934), (-1890,
    6045, 5310), (2250, 5634, -5613)), 0, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0338 : BasePool := (.node gPool6p16_pool16_part_0336
    gPool6p16_pool16_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0339 : BasePool := (.node gPool6p16_pool16_part_0335
    gPool6p16_pool16_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0340 : BasePool := (.leaf ⟨((7155, 4122, -354),
    (-3210, 5085, -5670), (-2610, 5046, 6003)), 0, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0341 : BasePool := (.leaf ⟨((-5715, 5862, -1134), (90,
    -1485, -8130), (-5970, -5634, 963)), 0, 5, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0342 : BasePool := (.node gPool6p16_pool16_part_0340
    gPool6p16_pool16_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0343 : BasePool := (.leaf ⟨((2115, 7830, -1590),
    (3270, -2349, -7218), (-7290, 1218, -3699)), 0, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0344 : BasePool := (.leaf ⟨((5085, 5970, -2610), (270,
    -3501, -7482), (-6510, 4518, -2349)), 0, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0345 : BasePool := (.node gPool6p16_pool16_part_0343
    gPool6p16_pool16_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0346 : BasePool := (.node gPool6p16_pool16_part_0342
    gPool6p16_pool16_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0347 : BasePool := (.node gPool6p16_pool16_part_0339
    gPool6p16_pool16_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0348 : BasePool := (.node gPool6p16_pool16_part_0332
    gPool6p16_pool16_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0349 : BasePool := (.leaf ⟨((7965, -2190, 270), (270,
    1971,
    8022), (-2190, -7722, 1971)), 0, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0350 : BasePool := (.leaf ⟨((-6525,
    4722, 1854), (2610, 5715, -5370), (-4350, -3654, -6003)), 0, 6, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0351 : BasePool := (.node gPool6p16_pool16_part_0349
    gPool6p16_pool16_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0352 : BasePool := (.leaf ⟨((5085, 3690, -5370), (3210,
    4509, 6138), (5670, -5862, 1341)), 0, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0353 : BasePool := (.leaf ⟨((2115,
    3270, 7290), (-7830, 2349, 1218), (-1590, -7218, 3699)), 0, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0354 : BasePool := (.node gPool6p16_pool16_part_0352
    gPool6p16_pool16_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0355 : BasePool := (.node gPool6p16_pool16_part_0351
    gPool6p16_pool16_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0356 : BasePool := (.leaf ⟨((-4995, -5802, -3114), (4410,
    -45, -6990), (4890, -5886, 3123)), 0, 6, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0357 : BasePool := (.leaf ⟨((7155, -162, -4134), (2190,
    7155, 3510), (3510, -4134, 6237)), 0, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0358 : BasePool := (.node gPool6p16_pool16_part_0356
    gPool6p16_pool16_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0359 : BasePool := (.leaf ⟨((1485, 7578, 2946), (3210,
    2205,
    -7290), (-7470, 2454, -2547)), 0, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0360 : BasePool := (.leaf ⟨((-5565, 2826, -5418), (4230,
    -3507, -6174), (-4410, -6930, 915)), 0, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0361 : BasePool := (.node gPool6p16_pool16_part_0359
    gPool6p16_pool16_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0362 : BasePool := (.node gPool6p16_pool16_part_0358
    gPool6p16_pool16_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0363 : BasePool := (.node gPool6p16_pool16_part_0355
    gPool6p16_pool16_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0364 : BasePool := (.leaf ⟨((-1015, -200, -8200), (5800,
    5825, -860), (5800, -5860, -575)), 3, 0,
    6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0365 : BasePool := (.leaf ⟨((-1245, -6210, -5310),
    (-3618,
    5235, -5274), (7326, 1530, -3507)), 0, 2, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0366 : BasePool := (.node gPool6p16_pool16_part_0364
    gPool6p16_pool16_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0367 : BasePool := (.leaf ⟨((-4509, -3690, -5862), (3210,
    5085, -5670), (6138, -5370, -1341)), 0, 2,
    13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0368 : BasePool := (.leaf ⟨((7293, -3510, 1674), (-1674,
    -6045, -5382), (3510, 4410, -6045)), 0, 2, 19,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0369 : BasePool := (.node gPool6p16_pool16_part_0367
    gPool6p16_pool16_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0370 : BasePool := (.node gPool6p16_pool16_part_0366
    gPool6p16_pool16_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0371 : BasePool := (.leaf ⟨((5139, 5310, -3702), (5970,
    -5715, 90), (-2502, -2730, -7389)),
    0, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0372 : BasePool := (.leaf ⟨((6093, -4410, 3426), (-4026,
    45,
    7218), (-3870, -6990, -2115)), 0, 3, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0373 : BasePool := (.node gPool6p16_pool16_part_0371
    gPool6p16_pool16_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0374 : BasePool := (.leaf ⟨((-8163, 270, -1266), (834,
    -5085, -6462), (-990, -6510, 4995)), 0, 3, 5,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0375 : BasePool := (.leaf ⟨((7875, -1890, -1650), (-462,
    -6435, 5166), (-2466, -4830, -6237)), 0, 3, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0376 : BasePool := (.node gPool6p16_pool16_part_0374
    gPool6p16_pool16_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0377 : BasePool := (.node gPool6p16_pool16_part_0373
    gPool6p16_pool16_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0378 : BasePool := (.node gPool6p16_pool16_part_0370
    gPool6p16_pool16_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0379 : BasePool := (.node gPool6p16_pool16_part_0363
    gPool6p16_pool16_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0380 : BasePool := (.node gPool6p16_pool16_part_0348
    gPool6p16_pool16_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0381 : BasePool := (.node gPool6p16_pool16_part_0317
    gPool6p16_pool16_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0382 : BasePool := (.leaf ⟨((4221, 6990, -1278), (5310,
    -2115, 5970), (4722, -3870, -5571)), 0, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0383 : BasePool := (.leaf ⟨((6435, 1890, -4830), (462,
    -7875,
    -2466), (-5166, 1650, -6237)), 0, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0384 : BasePool := (.node gPool6p16_pool16_part_0382
    gPool6p16_pool16_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0385 : BasePool := (.leaf ⟨((2157, 270, 7974), (7074,
    -3885,
    -1782), (3690, 7290, -1245)), 0, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0386 : BasePool := (.leaf ⟨((-1827, -7830, -1914),
    (-7914,
    2115,
    -1098), (1530, 1590, -7965)), 0, 3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0387 : BasePool := (.node gPool6p16_pool16_part_0385
    gPool6p16_pool16_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0388 : BasePool := (.node gPool6p16_pool16_part_0384
    gPool6p16_pool16_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0389 : BasePool := (.leaf ⟨((-8253, 354, -270),
    (270, 7965, 2190), (354, 2178, -7965)), 0, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0390 : BasePool := (.leaf ⟨((5715, -5970, 90), (-1134,
    -963,
    8130), (-5862, -5634, -1485)), 0, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0391 : BasePool := (.node gPool6p16_pool16_part_0389
    gPool6p16_pool16_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0392 : BasePool := (.leaf ⟨((3837, -666, 7290), (2250,
    -7725, -1890), (6966, 2862, -3405)), 0, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0393 : BasePool := (.leaf ⟨((-5085, -5970, -2610), (6174,
    -3357, -4350), (2082, -4626, 6525)), 0, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0394 : BasePool := (.node gPool6p16_pool16_part_0392
    gPool6p16_pool16_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0395 : BasePool := (.node gPool6p16_pool16_part_0391
    gPool6p16_pool16_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0396 : BasePool := (.node gPool6p16_pool16_part_0388
    gPool6p16_pool16_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0397 : BasePool := (.leaf ⟨((4269,
    -3042, 6390), (5058, 6531, -270), (-4950, 4050, 5235)), 0, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0398 : BasePool := (.leaf ⟨((6909, 1638,
    -4230), (-1062, -6909, -4410), (-4410, 4230, -5565)), 0, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0399 : BasePool := (.node gPool6p16_pool16_part_0397
    gPool6p16_pool16_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0400 : BasePool := (.leaf ⟨((-6051,
    -2682, -4950), (5418, -4749, -4050), (-1530, -6210, 5235)), 0, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0401 : BasePool := (.leaf ⟨((-7875,
    2250, 1110), (186, -3123, 7650), (2502, 7314, 2925)), 0, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0402 : BasePool := (.node gPool6p16_pool16_part_0400
    gPool6p16_pool16_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0403 : BasePool := (.node gPool6p16_pool16_part_0399
    gPool6p16_pool16_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0404 : BasePool := (.leaf ⟨((8205, -90, 990), (666,
    -5613,
    -6030), (738, 6066, -5565)), 0, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0405 : BasePool := (.leaf ⟨((5085,
    -5046, 4122), (5670, 6003, 354), (-3210, 2610, 7155)), 0, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0406 : BasePool := (.node gPool6p16_pool16_part_0404
    gPool6p16_pool16_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0407 : BasePool := (.leaf ⟨((-5715,
    -5886, -1002), (-4830, 5373, -4014), (3510, -2190, -7155)), 0, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0408 : BasePool := (.leaf ⟨((8205, -666,
    738), (-90, 5613, 6066), (-990, -6030, 5565)), 0, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0409 : BasePool := (.node gPool6p16_pool16_part_0407
    gPool6p16_pool16_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0410 : BasePool := (.node gPool6p16_pool16_part_0406
    gPool6p16_pool16_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0411 : BasePool := (.node gPool6p16_pool16_part_0403
    gPool6p16_pool16_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0412 : BasePool := (.node gPool6p16_pool16_part_0396
    gPool6p16_pool16_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0413 : BasePool := (.leaf ⟨((-6435, -5166, -462), (-4830,
    6237, -2466), (1890, -1650, -7875)), 0, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0414 : BasePool := (.leaf ⟨((-5565, -6030, 990), (990,
    -2211, -7902), (6030, -5202, 2211)), 0, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0415 : BasePool := (.node gPool6p16_pool16_part_0413
    gPool6p16_pool16_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0416 : BasePool := (.leaf ⟨((-7395, -522, -3654), (3690,
    -1245, -7290), (-90, -8154, 1347)), 0, 6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0417 : BasePool := (.leaf ⟨((7105, -1160, 4060), (-472,
    7679, 3020), (-4196, -2828, 6535)), 1, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0418 : BasePool := (.node gPool6p16_pool16_part_0416
    gPool6p16_pool16_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0419 : BasePool := (.node gPool6p16_pool16_part_0415
    gPool6p16_pool16_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0420 : BasePool := (.leaf ⟨((2233, -2156, 7660), (4756,
    -6017, -3080), (6380, 5240, -385)), 1, 1, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0421 : BasePool := (.leaf ⟨((-4511, -5348, -4400), (1540,
    4345, -6860), (6752, -4564, -1375)), 1, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0422 : BasePool := (.node gPool6p16_pool16_part_0420
    gPool6p16_pool16_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0423 : BasePool := (.leaf ⟨((-6535, 4820, -1540), (-3052,
    -5761, -5080), (-4036, -3448, 6335)), 1, 1, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0424 : BasePool := (.leaf ⟨((-5575, 1700, -5860), (3772,
    -5279, -5120), (-4796, -6128, 2785)), 1, 1, 5,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0425 : BasePool := (.node gPool6p16_pool16_part_0423
    gPool6p16_pool16_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0426 : BasePool := (.node gPool6p16_pool16_part_0422
    gPool6p16_pool16_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0427 : BasePool := (.node gPool6p16_pool16_part_0419
    gPool6p16_pool16_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0428 : BasePool := (.leaf ⟨((2785, 7780, 160), (7612,
    -2759,
    1660), (1616, -412,
    -8095)), 1, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0429 : BasePool := (.leaf ⟨((3937, 7216, -860), (-5216,
    3487, 5380), (5060, -2020, 6215)),
    1, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0430 : BasePool := (.node gPool6p16_pool16_part_0428
    gPool6p16_pool16_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0431 : BasePool := (.leaf ⟨((-7489, 2948, 1880), (580,
    -3335, 7540), (3448, 6964, 2815)),
    1, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0432 : BasePool := (.leaf ⟨((6881, -592, -4540), (-800,
    -8225, -140), (-4508, 556, -6905)), 1, 1,
    7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0433 : BasePool := (.node gPool6p16_pool16_part_0431
    gPool6p16_pool16_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0434 : BasePool := (.node gPool6p16_pool16_part_0430
    gPool6p16_pool16_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0435 : BasePool := (.leaf ⟨((7073, -2836, 3200), (2036,
    7673, 2300), (-3760, -1180,
    7265)), 1, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0436 : BasePool := (.leaf ⟨((-1849, -7732, -2260),
    (-3020,
    2815, -7160), (7468, -776,
    -3455)), 1, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0437 : BasePool := (.node gPool6p16_pool16_part_0435
    gPool6p16_pool16_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0438 : BasePool := (.leaf ⟨((-7585, -3280, 140), (-2912,
    6559, -4100), (1516,
    -3812, -7175)), 1, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0439 : BasePool := (.leaf ⟨((7895, -2440, -160), (-1928,
    -5879, -5480), (1504,
    5272, -6185)), 1, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0440 : BasePool := (.node gPool6p16_pool16_part_0438
    gPool6p16_pool16_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0441 : BasePool := (.node gPool6p16_pool16_part_0437
    gPool6p16_pool16_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0442 : BasePool := (.node gPool6p16_pool16_part_0434
    gPool6p16_pool16_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0443 : BasePool := (.node gPool6p16_pool16_part_0427
    gPool6p16_pool16_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0444 : BasePool := (.node gPool6p16_pool16_part_0412
    gPool6p16_pool16_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0445 : BasePool := (.leaf ⟨((-5879, 3928,
    -4280), (5800, 3625, -4640), (-328, -6304, -5335)), 1, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0446 : BasePool := (.leaf ⟨((5033, 5744,
    -3160), (-6256, 3017, -4480), (-1960, 5120, 6185)), 1, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0447 : BasePool := (.node gPool6p16_pool16_part_0445
    gPool6p16_pool16_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0448 : BasePool := (.leaf ⟨((-2881,
    -7108, 3080), (-1540, -2695, -7660), (7592, -3244, -385)), 1, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0449 : BasePool := (.leaf ⟨((6143,
    -1576, 5300), (-4376, 3457, 6100), (-3380, -7340, 1735)), 1, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0450 : BasePool := (.node gPool6p16_pool16_part_0448
    gPool6p16_pool16_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0451 : BasePool := (.node gPool6p16_pool16_part_0447
    gPool6p16_pool16_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0452 : BasePool := (.leaf ⟨((6559, -4988, 640), (-1820,
    -3335, -7340), (4688, 5684, -3745)), 1, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0453 : BasePool := (.leaf ⟨((-5545, -3760, -4840), (4208,
    -7081, 680), (-4456, -2008, 6665)), 1, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0454 : BasePool := (.node gPool6p16_pool16_part_0452
    gPool6p16_pool16_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0455 : BasePool := (.leaf ⟨((-4777, -6136, -2800), (6664,
    -4823, -800), (-1040, -2720, 7735)), 1, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0456 : BasePool := (.leaf ⟨((6521, 428, 5060), (-4460,
    -3455, 6040), (2428, -7496, -2495)), 1, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0457 : BasePool := (.node gPool6p16_pool16_part_0455
    gPool6p16_pool16_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0458 : BasePool := (.node gPool6p16_pool16_part_0454
    gPool6p16_pool16_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0459 : BasePool := (.node gPool6p16_pool16_part_0451
    gPool6p16_pool16_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0460 : BasePool := (.leaf ⟨((-7169, 4108, -200), (-3020,
    -4985, 5860), (2792, 5156, 5825)),
    1, 1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0461 : BasePool := (.leaf ⟨((-7673, 2836, 1180), (-2036,
    -7073, 3760), (2300, 3200, 7265)), 1, 1,
    18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0462 : BasePool := (.node gPool6p16_pool16_part_0460
    gPool6p16_pool16_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0463 : BasePool := (.leaf ⟨((-2233, -6844, -4060), (-956,
    4417, -6920), (7900, -1400, -1985)),
    1, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0464 : BasePool := (.leaf ⟨((6335, 5180, 1160), (4988,
    -5191, -4060), (-1816, 3812, -7105)), 1, 1,
    19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0465 : BasePool := (.node gPool6p16_pool16_part_0463
    gPool6p16_pool16_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0466 : BasePool := (.node gPool6p16_pool16_part_0462
    gPool6p16_pool16_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0467 : BasePool := (.leaf ⟨((5569, 1180, 5992), (4508,
    -6265, -2956), (4120, 5260,
    -4865)), 1, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0468 : BasePool := (.leaf ⟨((-6647, 1960, 4504), (-280,
    7415, -3640), (-4904, -3080,
    -5897)), 1, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0469 : BasePool := (.node gPool6p16_pool16_part_0467
    gPool6p16_pool16_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0470 : BasePool := (.leaf ⟨((-3839, -6860, -2552),
    (-7052,
    2695, 3364), (-1960,
    3740, -7105)), 1, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0471 : BasePool := (.leaf ⟨((2687, 7400, 2516), (-7400,
    3265, -1700), (-2516, -1700,
    7687)), 1, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0472 : BasePool := (.node gPool6p16_pool16_part_0470
    gPool6p16_pool16_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0473 : BasePool := (.node gPool6p16_pool16_part_0469
    gPool6p16_pool16_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0474 : BasePool := (.node gPool6p16_pool16_part_0466
    gPool6p16_pool16_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0475 : BasePool := (.node gPool6p16_pool16_part_0459
    gPool6p16_pool16_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0476 : BasePool := (.leaf ⟨((4543, 5080, -4676), (4840,
    -6335, -2180), (-4924, -1540, -6457)), 1, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0477 : BasePool := (.leaf ⟨((4345, 5740, 4060), (-2156,
    -3455, 7192), (6692, -4840, -319)), 1, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0478 : BasePool := (.node gPool6p16_pool16_part_0476
    gPool6p16_pool16_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0479 : BasePool := (.leaf ⟨((7873, -1820, -1736), (1820,
    185, 8060), (-1736, -8060, 577)), 1, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0480 : BasePool := (.leaf ⟨((-7615, 3140, 680), (3196,
    7225,
    2428), (328, 2500, -7871)), 1, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0481 : BasePool := (.node gPool6p16_pool16_part_0479
    gPool6p16_pool16_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0482 : BasePool := (.node gPool6p16_pool16_part_0478
    gPool6p16_pool16_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0483 : BasePool := (.leaf ⟨((5047, -800, 6496), (-1760,
    7735, 2320), (-6304, -2800, 4553)), 1, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0484 : BasePool := (.leaf ⟨((3839, -1960, 7052), (-2552,
    7105,
    3364), (-6860, -3740, 2695)), 1, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0485 : BasePool := (.node gPool6p16_pool16_part_0483
    gPool6p16_pool16_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0486 : BasePool := (.leaf ⟨((-3103, -1540, -7504), (4060,
    6535, -3020), (6496, -4820, -1697)), 1, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0487 : BasePool := (.leaf ⟨((8225, -640, 500), (784,
    7585,
    -3188), (-212, 3220, 7609)), 1, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0488 : BasePool := (.node gPool6p16_pool16_part_0486
    gPool6p16_pool16_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0489 : BasePool := (.node gPool6p16_pool16_part_0485
    gPool6p16_pool16_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0490 : BasePool := (.node gPool6p16_pool16_part_0482
    gPool6p16_pool16_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0491 : BasePool := (.leaf ⟨((-6401, 1420,
    5032), (-5132, -185, -6476), (-1000, -8140, 1025)), 1, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0492 : BasePool := (.leaf ⟨((7967, 1340,
    -1744), (-1180, 8135, 860), (1856, -580, 8033)), 1, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0493 : BasePool := (.node gPool6p16_pool16_part_0491
    gPool6p16_pool16_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0494 : BasePool := (.leaf ⟨((4777, 2800,
    6136), (-1040, 7735, -2720), (-6664, 800, 4823)), 1, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0495 : BasePool := (.leaf ⟨((4409, 6980, -388),
    (3812, -2785, -6784), (-5860, 3440, -4705)), 1, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0496 : BasePool := (.node gPool6p16_pool16_part_0494
    gPool6p16_pool16_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0497 : BasePool := (.node gPool6p16_pool16_part_0493
    gPool6p16_pool16_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0498 : BasePool := (.leaf ⟨((5879,
    5480, 1928), (-5272, 6185, -1504), (-2440, -160, 7895)), 1, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0499 : BasePool := (.leaf ⟨((-3625, 4640,
    -5800), (3616, -4535, -5888), (-6488, -5120, -41)), 1, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0500 : BasePool := (.node gPool6p16_pool16_part_0498
    gPool6p16_pool16_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0501 : BasePool := (.leaf ⟨((-2425,
    140, -7900), (7756, -1535, -2408), (-1508, -8120, 319)), 1, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0502 : BasePool := (.leaf ⟨((2311, 6700,
    4252), (748, 4225, -7064), (-7900, 2360, 575)), 1, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0503 : BasePool := (.node gPool6p16_pool16_part_0501
    gPool6p16_pool16_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0504 : BasePool := (.node gPool6p16_pool16_part_0500
    gPool6p16_pool16_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0505 : BasePool := (.node gPool6p16_pool16_part_0497
    gPool6p16_pool16_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0506 : BasePool := (.node gPool6p16_pool16_part_0490
    gPool6p16_pool16_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0507 : BasePool := (.node gPool6p16_pool16_part_0475
    gPool6p16_pool16_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0508 : BasePool := (.node gPool6p16_pool16_part_0444
    gPool6p16_pool16_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0509 : BasePool := (.node gPool6p16_pool16_part_0381
    gPool6p16_pool16_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p16_pool16_part_0510 : BasePool := (.node gPool6p16_pool16_part_0254
    gPool6p16_pool16_part_0509)

/-- Generated certificate root. -/
noncomputable def pool16 : BasePool := gPool6p16_pool16_part_0510

theorem pool16_ok : poolValid 19 29 dirs19 dirs29 pool16 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
