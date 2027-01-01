/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p66 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool66` for the quad geo pool6p66 case. -/
noncomputable abbrev gPool6p66_pool66_part_0000 : BasePool := (.leaf ⟨((-1485, -6450, 4950), (990,
    4851, 6618), (-8070, 1782, -99)), 0, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0001 : BasePool := (.leaf ⟨((7965, 1530, 1590), (-1590,
    8109,
    162), (-1530, -462, 8109)), 0, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0002 : BasePool := (.node gPool6p66_pool66_part_0000
    gPool6p66_pool66_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0003 : BasePool := (.leaf ⟨((2593, 7540, 2176), (-4780,
    3335,
    -5860), (-6224, 580, 5407)), 1, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0004 : BasePool := (.leaf ⟨((-8033, 580, -1856), (860,
    8135,
    -1180),
    (1744, -1340, -7967)), 1, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0005 : BasePool := (.node gPool6p66_pool66_part_0003
    gPool6p66_pool66_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0006 : BasePool := (.node gPool6p66_pool66_part_0002
    gPool6p66_pool66_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0007 : BasePool := (.leaf ⟨((-2695, -7732, 1124), (7660,
    -2849, -1232), (1540, 640, 8095)), 1, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0008 : BasePool := (.leaf ⟨((2815, 5260, -5720), (-7540,
    377,
    -3364), (-1880, 6364, 4927)), 1, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0009 : BasePool := (.node gPool6p66_pool66_part_0007
    gPool6p66_pool66_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0010 : BasePool := (.leaf ⟨((-6215, 2836, -4652), (-2540,
    4735, 6280), (4820, 6152, -2689)), 1, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0011 : BasePool := (.leaf ⟨((1735, -5300, 6100), (3380,
    6143,
    4376), (-7340, 1576, 3457)), 1, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0012 : BasePool := (.node gPool6p66_pool66_part_0010
    gPool6p66_pool66_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0013 : BasePool := (.node gPool6p66_pool66_part_0009
    gPool6p66_pool66_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0014 : BasePool := (.node gPool6p66_pool66_part_0006
    gPool6p66_pool66_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0015 : BasePool := (.leaf ⟨((-7609, -3220,
    -212), (-3188, 7585, -784), (500, -640, -8225)), 2, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0016 : BasePool := (.leaf ⟨((7865, -1540, 2020),
    (2044, -65, -8008), (1508, 8120, 319)), 2, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0017 : BasePool := (.node gPool6p66_pool66_part_0015
    gPool6p66_pool66_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0018 : BasePool := (.leaf ⟨((-545, 3760, 7340),
    (5216, 5855, -2612), (-6388, 4460, -2759)), 2, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0019 : BasePool := (.leaf ⟨((-1207, 7760, -2576), (80,
    2615, 7840), (8176, 1120, -457)), 2, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0020 : BasePool := (.node gPool6p66_pool66_part_0018
    gPool6p66_pool66_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0021 : BasePool := (.node gPool6p66_pool66_part_0017
    gPool6p66_pool66_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0022 : BasePool := (.leaf ⟨((-8135, -1340, -580),
    (-1156, 3905, 7192), (-892, 7160, -4031)), 2, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0023 : BasePool := (.leaf ⟨((-4703, -3200, 5996), (80,
    7265, 3940), (-6796, 2300, -4103)), 2, 2, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0024 : BasePool := (.node gPool6p66_pool66_part_0022
    gPool6p66_pool66_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0025 : BasePool := (.leaf ⟨((-4225, -3640, 6100),
    (3944, -7105, -1508), (5908, 2140, 5369)), 2, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0026 : BasePool := (.leaf ⟨((-1535, -4760, -6580),
    (4984, 4735, -4588), (6412, -4820, 1991)), 2, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0027 : BasePool := (.node gPool6p66_pool66_part_0025
    gPool6p66_pool66_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0028 : BasePool := (.node gPool6p66_pool66_part_0024
    gPool6p66_pool66_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0029 : BasePool := (.node gPool6p66_pool66_part_0021
    gPool6p66_pool66_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0030 : BasePool := (.node gPool6p66_pool66_part_0014
    gPool6p66_pool66_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0031 : BasePool := (.leaf ⟨((-3071, -6440, 4172), (-7672,
    2495, -1796), (140, -4540, -6905)), 2, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0032 : BasePool := (.leaf ⟨((3839, 5480, 4852), (-5048,
    -1985, 6236), (5300, -5860, 2425)), 2, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0033 : BasePool := (.node gPool6p66_pool66_part_0031
    gPool6p66_pool66_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0034 : BasePool := (.leaf ⟨((3137, 7160, -2684), (7640,
    -2815, 1420), (316, -3020, -7687)), 2, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0035 : BasePool := (.leaf ⟨((7367, -1180, 3556), (-3140,
    2335, 7280), (-2044, -7840, 1633)), 2, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0036 : BasePool := (.node gPool6p66_pool66_part_0034
    gPool6p66_pool66_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0037 : BasePool := (.node gPool6p66_pool66_part_0033
    gPool6p66_pool66_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0038 : BasePool := (.leaf ⟨((1721, 1340, 7972), (7228,
    -3905, -904), (3620, 7160, -1985)), 2, 3, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0039 : BasePool := (.leaf ⟨((1375, 8140, -400), (-596,
    505,
    8228), (8128, -1340, 671)), 2, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0040 : BasePool := (.node gPool6p66_pool66_part_0038
    gPool6p66_pool66_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0041 : BasePool := (.leaf ⟨((-7745, 2440, -1540), (2744,
    4865, -6092), (-892, -6220, -5369)), 2, 3, 17,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0042 : BasePool := (.leaf ⟨((2785, 5008, -5956), (-3520,
    -4831, -5708), (-6940, 4460, 505)), 2, 5, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0043 : BasePool := (.node gPool6p66_pool66_part_0041
    gPool6p66_pool66_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0044 : BasePool := (.node gPool6p66_pool66_part_0040
    gPool6p66_pool66_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0045 : BasePool := (.node gPool6p66_pool66_part_0037
    gPool6p66_pool66_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0046 : BasePool := (.leaf ⟨((1985, 7160, -3620), (-7400,
    193, -3676), (-3100, 4124,
    6457)), 2, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0047 : BasePool := (.leaf ⟨((7585, -2192, 2444), (-2080,
    -7969, -692), (2540, 20, -7865)),
    2, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0048 : BasePool := (.node gPool6p66_pool66_part_0046
    gPool6p66_pool66_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0049 : BasePool := (.leaf ⟨((7465, 2464, 2552), (-1760,
    7735, -2320), (-3080, 1552, 7511)),
    2, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0050 : BasePool := (.leaf ⟨((-2015, 5200, -6100), (-8000,
    -1697, 1196), (-500, 6196, 5447)), 2, 6,
    5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0051 : BasePool := (.node gPool6p66_pool66_part_0049
    gPool6p66_pool66_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0052 : BasePool := (.node gPool6p66_pool66_part_0048
    gPool6p66_pool66_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0053 : BasePool := (.leaf ⟨((6265, 5260, -1180), (-3500,
    2593, -7024), (-4100, 5824,
    4193)), 2, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0054 : BasePool := (.leaf ⟨((385, 8020, -1960), (-7060,
    1337, 4084), (4280, 1484, 6913)),
    2, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0055 : BasePool := (.node gPool6p66_pool66_part_0053
    gPool6p66_pool66_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0056 : BasePool := (.leaf ⟨((-1247, 6380, 5104), (1100,
    -4985, 6500), (8096, 1660, -97)),
    3, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0057 : BasePool := (.leaf ⟨((-4423, -500, -6964), (-6700,
    -2015, 4400), (-1964, 8000, 673)), 3, 2,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0058 : BasePool := (.node gPool6p66_pool66_part_0056
    gPool6p66_pool66_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0059 : BasePool := (.node gPool6p66_pool66_part_0055
    gPool6p66_pool66_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0060 : BasePool := (.node gPool6p66_pool66_part_0052
    gPool6p66_pool66_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0061 : BasePool := (.node gPool6p66_pool66_part_0045
    gPool6p66_pool66_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0062 : BasePool := (.node gPool6p66_pool66_part_0030
    gPool6p66_pool66_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0063 : BasePool := (.leaf ⟨((-1849, -5060, 6268), (5732,
    -5345,
    -2624), (5660, 3760, 4705)), 4, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0064 : BasePool := (.leaf ⟨((-1705, -5240, 6160), (-7304,
    -1705,
    -3472), (3472, -6160, -4279)), 4, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0065 : BasePool := (.node gPool6p66_pool66_part_0063
    gPool6p66_pool66_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0066 : BasePool := (.leaf ⟨((2975, 7360, -2300), (6256,
    -3745, -3892), (-4508, -340, -6919)), 4, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0067 : BasePool := (.leaf ⟨((-1081, -2780, 7708), (-4292,
    6815, 1856), (-6980, -3760, -2335)), 4, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0068 : BasePool := (.node gPool6p66_pool66_part_0066
    gPool6p66_pool66_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0069 : BasePool := (.node gPool6p66_pool66_part_0065
    gPool6p66_pool66_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0070 : BasePool := (.leaf ⟨((4735, 4760,
    4820), (-5800, 5887, -116), (-3500, -3316, 6713)), 4, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0071 : BasePool := (.leaf ⟨((-1015, -1160,
    -8120), (200, -8183, 1144), (-8200, -56, 1033)), 4, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0072 : BasePool := (.node gPool6p66_pool66_part_0070
    gPool6p66_pool66_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0073 : BasePool := (.leaf ⟨((7155, -2190,
    -3510), (-162, -7155, 4134), (-4134, -3510, -6237)), 0, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0074 : BasePool := (.leaf ⟨((-7127, 4120,
    -736), (-1000, -265, 8200), (4064, 7160, 727)), 2, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0075 : BasePool := (.node gPool6p66_pool66_part_0073
    gPool6p66_pool66_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0076 : BasePool := (.node gPool6p66_pool66_part_0072
    gPool6p66_pool66_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0077 : BasePool := (.node gPool6p66_pool66_part_0069
    gPool6p66_pool66_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0078 : BasePool := (.leaf ⟨((-5951, 5240, 2332), (5368,
    3905, 4924), (2020, 5060, -6215)), 3, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0079 : BasePool := (.leaf ⟨((-2111, -3940, 6952), (3548,
    -6905, -2836), (7160, 2260, 3455)), 3, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0080 : BasePool := (.node gPool6p66_pool66_part_0078
    gPool6p66_pool66_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0081 : BasePool := (.leaf ⟨((4319, -6380, 2992), (308,
    -3335, -7556), (7040, 4060, -1505)), 4, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0082 : BasePool := (.leaf ⟨((-2057, 4840, 6376), (680,
    6665,
    -4840), (-7976, -680, -2057)), 1, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0083 : BasePool := (.node gPool6p66_pool66_part_0081
    gPool6p66_pool66_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0084 : BasePool := (.node gPool6p66_pool66_part_0080
    gPool6p66_pool66_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0085 : BasePool := (.leaf ⟨((-4345, 4564, -5348), (6860,
    1375, -4400), (-1540, -6752, -4511)), 4, 5, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0086 : BasePool := (.leaf ⟨((6815, -4640, 580), (-1856,
    -3625, -7192), (4292, 5800, -4031)), 4, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0087 : BasePool := (.node gPool6p66_pool66_part_0085
    gPool6p66_pool66_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0088 : BasePool := (.leaf ⟨((7337, 3016, 2320), (3016,
    -1537, -7540), (-2320, 7540, -2465)), 4, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0089 : BasePool := (.leaf ⟨((-2465, -7888, 116), (-2320,
    841, 7888), (-7540, 2320, -2465)), 4, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0090 : BasePool := (.node gPool6p66_pool66_part_0088
    gPool6p66_pool66_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0091 : BasePool := (.node gPool6p66_pool66_part_0087
    gPool6p66_pool66_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0092 : BasePool := (.node gPool6p66_pool66_part_0084
    gPool6p66_pool66_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0093 : BasePool := (.node gPool6p66_pool66_part_0077
    gPool6p66_pool66_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0094 : BasePool := (.leaf ⟨((2615, 4640, -6320), (1120,
    -6815, -4540), (-7760, 580,
    -2785)), 2, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0095 : BasePool := (.leaf ⟨((4295, -5860, 3940), (7060,
    3655, -2260), (-140, 4540, 6905)),
    2, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0096 : BasePool := (.node gPool6p66_pool66_part_0094
    gPool6p66_pool66_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0097 : BasePool := (.leaf ⟨((-5545, 6040, 1040), (-4840,
    -3455, -5740), (-3760, -4460,
    5855)), 3, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0098 : BasePool := (.leaf ⟨((2825, 7400, 2360), (-1400,
    -1985, 7900), (7640, -3100, 575)),
    1, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0099 : BasePool := (.node gPool6p66_pool66_part_0097
    gPool6p66_pool66_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0100 : BasePool := (.node gPool6p66_pool66_part_0096
    gPool6p66_pool66_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0101 : BasePool := (.leaf ⟨((-3459, 7038, -2610), (738,
    -2541, -7830), (-7470,
    -3510, 435)), 0, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0102 : BasePool := (.leaf ⟨((-4803, -4950, -4554),
    (-4554,
    -1725, 6678), (-4950,
    6390, -1725)), 0, 2, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0103 : BasePool := (.node gPool6p66_pool66_part_0101
    gPool6p66_pool66_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0104 : BasePool := (.leaf ⟨((-4365, 6990, -630), (-4878,
    -3555, -5646),
    (-5046, -2610, 6003)), 0, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0105 : BasePool := (.leaf ⟨((3555, -4878, 5646), (6990,
    4365, -630),
    (-2610, 5046, 6003)), 0, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0106 : BasePool := (.node gPool6p66_pool66_part_0104
    gPool6p66_pool66_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0107 : BasePool := (.node gPool6p66_pool66_part_0103
    gPool6p66_pool66_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0108 : BasePool := (.node gPool6p66_pool66_part_0100
    gPool6p66_pool66_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0109 : BasePool := (.leaf ⟨((6525, -3858, 3294),
    (2610, 7155, 3210), (-4350, -1494, 6867)), 0, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0110 : BasePool := (.leaf ⟨((6525, 3858, -3294),
    (-2610, 7155, 3210), (4350, -1494, 6867)), 0, 6, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0111 : BasePool := (.node gPool6p66_pool66_part_0109
    gPool6p66_pool66_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0112 : BasePool := (.leaf ⟨((-7745, -2360,
    1660), (-2440, 7895, -160), (-1540, -640, -8095)), 1, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0113 : BasePool := (.leaf ⟨((6815, 4640, -580),
    (1120, -2615, -7760), (-4540, 6320, -2785)), 1, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0114 : BasePool := (.node gPool6p66_pool66_part_0112
    gPool6p66_pool66_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0115 : BasePool := (.node gPool6p66_pool66_part_0111
    gPool6p66_pool66_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0116 : BasePool := (.leaf ⟨((2615,
    -4640, 6320), (-1120, -6815, -4540), (7760, 580, -2785)), 3, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0117 : BasePool := (.leaf ⟨((1245, -5310,
    -6210), (1422, -6045, 5454), (-8046, -1890, 3)), 0, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0118 : BasePool := (.node gPool6p66_pool66_part_0116
    gPool6p66_pool66_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0119 : BasePool := (.leaf ⟨((3913, -3440,
    -6416), (7280, 1865, 3440), (16, -7280, 3913)), 1, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0120 : BasePool := (.leaf ⟨((-2335, -3940, -6880),
    (5564, 4295, -4348), (5648, -5860, 1439)), 1, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0121 : BasePool := (.node gPool6p66_pool66_part_0119
    gPool6p66_pool66_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0122 : BasePool := (.node gPool6p66_pool66_part_0118
    gPool6p66_pool66_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0123 : BasePool := (.node gPool6p66_pool66_part_0115
    gPool6p66_pool66_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0124 : BasePool := (.node gPool6p66_pool66_part_0108
    gPool6p66_pool66_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0125 : BasePool := (.node gPool6p66_pool66_part_0093
    gPool6p66_pool66_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0126 : BasePool := (.node gPool6p66_pool66_part_0062
    gPool6p66_pool66_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0127 : BasePool := (.leaf ⟨((-2951, 6100, 4732), (2132,
    -4225, 6776), (7420, 3640, -65)), 1, 2, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0128 : BasePool := (.leaf ⟨((-4127, 7120, -764), (-3520,
    -2785, -6940), (-6236, -3140, 4423)), 1, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0129 : BasePool := (.node gPool6p66_pool66_part_0127
    gPool6p66_pool66_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0130 : BasePool := (.leaf ⟨((5249, 6380, -232), (-5932,
    4985, 2876), (2360, -1660, 7745)), 1, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0131 : BasePool := (.leaf ⟨((6047, 4640, -3196), (-3760,
    6815, 2780), (4196, -580, 7097)), 1, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0132 : BasePool := (.node gPool6p66_pool66_part_0130
    gPool6p66_pool66_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0133 : BasePool := (.node gPool6p66_pool66_part_0129
    gPool6p66_pool66_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0134 : BasePool := (.leaf ⟨((4319, 6380, -2992), (-308,
    -3335, -7556), (-7040, 4060, -1505)), 1, 3, 17,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0135 : BasePool := (.leaf ⟨((-7393, -3520, 1124), (-2320,
    2465, -7540), (2876, -7060, -3193)), 1, 3, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0136 : BasePool := (.node gPool6p66_pool66_part_0134
    gPool6p66_pool66_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0137 : BasePool := (.leaf ⟨((5897, -5704, 1000), (904,
    -503,
    -8200), (5720, 5960, 265)), 2, 1, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0138 : BasePool := (.leaf ⟨((-3455, 2260, 7160), (7468,
    1849, 3020), (-776, 7732, -2815)), 2, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0139 : BasePool := (.node gPool6p66_pool66_part_0137
    gPool6p66_pool66_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0140 : BasePool := (.node gPool6p66_pool66_part_0136
    gPool6p66_pool66_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0141 : BasePool := (.node gPool6p66_pool66_part_0133
    gPool6p66_pool66_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0142 : BasePool := (.leaf ⟨((-5575, -6100, -140), (5708,
    -5281, 2800), (-2156, 1792, 7775)),
    2, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0143 : BasePool := (.leaf ⟨((727, -4064, 7160), (736,
    -7127,
    -4120), (8200, 1000, -265)), 2, 1,
    18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0144 : BasePool := (.node gPool6p66_pool66_part_0142
    gPool6p66_pool66_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0145 : BasePool := (.leaf ⟨((-6713, 3316, 3500), (116,
    -5887, 5800), (4820, 4760, 4735)), 2, 1,
    19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0146 : BasePool := (.leaf ⟨((1537, -5684, -5800), (5516,
    5063, -3500), (5960, -3220, 4735)), 2, 1, 19,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0147 : BasePool := (.node gPool6p66_pool66_part_0145
    gPool6p66_pool66_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0148 : BasePool := (.node gPool6p66_pool66_part_0144
    gPool6p66_pool66_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0149 : BasePool := (.leaf ⟨((3199, -6380, -4168), (7532,
    3335, 676), (1160, -4060, 7105)),
    2, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0150 : BasePool := (.leaf ⟨((-5057, -6440, 1124), (6520,
    -4865, 1460), (-476, 1780, 8057)), 2, 2, 6,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0151 : BasePool := (.node gPool6p66_pool66_part_0149
    gPool6p66_pool66_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0152 : BasePool := (.leaf ⟨((-1751, 6520, -4768), (4232,
    -3415, -6224), (-6880, -3760, -2615)), 2,
    2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0153 : BasePool := (.leaf ⟨((1537, -5960, 5516), (-5800,
    -4735, -3500), (5684, -3220, -5063)), 2, 2,
    12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0154 : BasePool := (.node gPool6p66_pool66_part_0152
    gPool6p66_pool66_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0155 : BasePool := (.node gPool6p66_pool66_part_0151
    gPool6p66_pool66_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0156 : BasePool := (.node gPool6p66_pool66_part_0148
    gPool6p66_pool66_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0157 : BasePool := (.node gPool6p66_pool66_part_0141
    gPool6p66_pool66_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0158 : BasePool := (.leaf ⟨((4511, -1540, -6752), (-5348,
    4345, -4564),
    (4400, 6860, 1375)), 2, 2, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0159 : BasePool := (.leaf ⟨((-2695, 6860, -3740), (-5204,
    1375, 6272), (5828,
    4400, 3871)), 2, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0160 : BasePool := (.node gPool6p66_pool66_part_0158
    gPool6p66_pool66_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0161 : BasePool := (.leaf ⟨((-2111, 3940, -6952), (-3548,
    -6905, -2836),
    (-7160, 2260, 3455)), 2, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0162 : BasePool := (.leaf ⟨((-4151, -4400, -5632), (1232,
    5975, -5576),
    (7040, -3640, -2345)), 2, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0163 : BasePool := (.node gPool6p66_pool66_part_0161
    gPool6p66_pool66_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0164 : BasePool := (.node gPool6p66_pool66_part_0160
    gPool6p66_pool66_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0165 : BasePool := (.leaf ⟨((-3319, 2360, 7192), (-1592,
    -7895, 1856), (7400, -640, 3625)), 2, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0166 : BasePool := (.leaf ⟨((4183, 5800, -4144), (-6440,
    1015,
    -5080), (-3056, 5800, 5033)), 2, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0167 : BasePool := (.node gPool6p66_pool66_part_0165
    gPool6p66_pool66_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0168 : BasePool := (.leaf ⟨((-1799, 7780, 2132), (868,
    -1985,
    7976), (8020, 1960, -385)), 2, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0169 : BasePool := (.leaf ⟨((4025, 3140, -6500), (2564,
    6335, 4648),
    (6748, -4280, 2111)), 2, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0170 : BasePool := (.node gPool6p66_pool66_part_0168
    gPool6p66_pool66_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0171 : BasePool := (.node gPool6p66_pool66_part_0167
    gPool6p66_pool66_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0172 : BasePool := (.node gPool6p66_pool66_part_0164
    gPool6p66_pool66_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0173 : BasePool := (.leaf ⟨((-1505, -7040, -4060),
    (6416, 1505, -4988), (4988, -4060, 5191)), 2, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0174 : BasePool := (.leaf ⟨((7585, -2540, -2080), (2444,
    7865, -692), (2192, 20, 7969)), 2, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0175 : BasePool := (.node gPool6p66_pool66_part_0173
    gPool6p66_pool66_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0176 : BasePool := (.leaf ⟨((6017, 5240, -2156), (-3080,
    385, -7660), (-4756, 6380, 2233)), 2, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0177 : BasePool := (.leaf ⟨((1735, 3844, -7108), (-8060,
    1345,
    -1240), (580, 7192, 4031)), 2, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0178 : BasePool := (.node gPool6p66_pool66_part_0176
    gPool6p66_pool66_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0179 : BasePool := (.node gPool6p66_pool66_part_0175
    gPool6p66_pool66_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0180 : BasePool := (.leaf ⟨((1505, -8068, 976), (2140,
    1351, 7868), (-7840, -1180, 2335)), 2, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0181 : BasePool := (.leaf ⟨((55, -3632, 7424), (8240,
    599,
    232), (-640, 7400, 3625)), 2, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0182 : BasePool := (.node gPool6p66_pool66_part_0180
    gPool6p66_pool66_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0183 : BasePool := (.leaf ⟨((-5215, -5120, 3860), (-5488,
    991,
    -6100), (3316, -6412, -4025)), 3, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0184 : BasePool := (.leaf ⟨((7295, 2260, -3160), (-2668,
    7801,
    -580), (2824, 1532, 7615)), 3, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0185 : BasePool := (.node gPool6p66_pool66_part_0183
    gPool6p66_pool66_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0186 : BasePool := (.node gPool6p66_pool66_part_0182
    gPool6p66_pool66_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0187 : BasePool := (.node gPool6p66_pool66_part_0179
    gPool6p66_pool66_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0188 : BasePool := (.node gPool6p66_pool66_part_0172
    gPool6p66_pool66_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0189 : BasePool := (.node gPool6p66_pool66_part_0157
    gPool6p66_pool66_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0190 : BasePool := (.leaf ⟨((-2335, -6980, -3760), (7708,
    -1081, -2780), (1856, -4292, 6815)), 3, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0191 : BasePool := (.leaf ⟨((4865, 6520, 1460), (-3512,
    959,
    7420), (5684, -4988, 3335)), 3, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0192 : BasePool := (.node gPool6p66_pool66_part_0190
    gPool6p66_pool66_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0193 : BasePool := (.leaf ⟨((97, -7804, -2720), (-4196,
    2297, -6740), (7120, 1460, -3935)), 3, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0194 : BasePool := (.leaf ⟨((5951, -5732, 200), (3940,
    4295,
    5860), (-4168, -4124, 5825)), 3, 1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0195 : BasePool := (.node gPool6p66_pool66_part_0193
    gPool6p66_pool66_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0196 : BasePool := (.node gPool6p66_pool66_part_0192
    gPool6p66_pool66_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0197 : BasePool := (.leaf ⟨((-4511, 4400, -5348), (6752,
    1375, -4564), (-1540, -6860, -4345)), 3, 2, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0198 : BasePool := (.leaf ⟨((7367, -3140, -2044), (1180,
    -2335, 7840), (-3556, -7280, -1633)), 3, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0199 : BasePool := (.node gPool6p66_pool66_part_0197
    gPool6p66_pool66_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0200 : BasePool := (.leaf ⟨((-4183, 3760, 6056), (7120,
    1865, 3760), (344, 7120, -4183)), 3, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0201 : BasePool := (.leaf ⟨((4417, 5960, -3644), (-6680,
    4865, -140), (2044, 3020, 7417)), 3, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0202 : BasePool := (.node gPool6p66_pool66_part_0200
    gPool6p66_pool66_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0203 : BasePool := (.node gPool6p66_pool66_part_0199
    gPool6p66_pool66_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0204 : BasePool := (.node gPool6p66_pool66_part_0196
    gPool6p66_pool66_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0205 : BasePool := (.leaf ⟨((-6815, 4676, -32), (4060,
    5945,
    4060), (2320, 3332, -7199)), 3,
    5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0206 : BasePool := (.leaf ⟨((7415, 3640, -280), (3080,
    -5897, 4904), (1960, -4504, -6647)), 3, 5, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0207 : BasePool := (.node gPool6p66_pool66_part_0205
    gPool6p66_pool66_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0208 : BasePool := (.leaf ⟨((8135, -932, 1124), (-1180,
    -449, 8168), (-860, -8200, -575)), 3, 5, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0209 : BasePool := (.leaf ⟨((-265, -5960, 5720), (8200,
    503,
    904), (-1000, 5704, 5897)), 3, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0210 : BasePool := (.node gPool6p66_pool66_part_0208
    gPool6p66_pool66_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0211 : BasePool := (.node gPool6p66_pool66_part_0207
    gPool6p66_pool66_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0212 : BasePool := (.leaf ⟨((385, 7976, -2132), (1960,
    1985,
    7780), (8020, -868, -1799)), 3, 5, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0213 : BasePool := (.leaf ⟨((4345, -6412, 2884), (-6860,
    -4609, 88), (1540, -2440, -7745)), 3, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0214 : BasePool := (.node gPool6p66_pool66_part_0212
    gPool6p66_pool66_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0215 : BasePool := (.leaf ⟨((6497, 2596, -4400), (4796,
    -647, 6700), (1760, -7820, -2015)), 4, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0216 : BasePool := (.leaf ⟨((6047, -4640, 3196), (3760,
    6815, 2780), (-4196, -580, 7097)), 4, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0217 : BasePool := (.node gPool6p66_pool66_part_0215
    gPool6p66_pool66_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0218 : BasePool := (.node gPool6p66_pool66_part_0214
    gPool6p66_pool66_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0219 : BasePool := (.node gPool6p66_pool66_part_0211
    gPool6p66_pool66_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0220 : BasePool := (.node gPool6p66_pool66_part_0204
    gPool6p66_pool66_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0221 : BasePool := (.leaf ⟨((-1415, -8140, -220), (6644,
    -1025, -4808), (4708, -1000,
    6719)), 4, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0222 : BasePool := (.leaf ⟨((-2335, 3940, 6880), (-5564,
    4295, -4348), (-5648, -5860,
    1439)), 4, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0223 : BasePool := (.node gPool6p66_pool66_part_0221
    gPool6p66_pool66_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0224 : BasePool := (.leaf ⟨((-1247, 6380, -5104), (1100,
    -4985, -6500), (-8096,
    -1660, -97)), 4, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0225 : BasePool := (.leaf ⟨((-2951, -6100, -4732),
    (-2132,
    -4225, 6776), (-7420,
    3640, -65)), 4, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0226 : BasePool := (.node gPool6p66_pool66_part_0224
    gPool6p66_pool66_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0227 : BasePool := (.node gPool6p66_pool66_part_0223
    gPool6p66_pool66_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0228 : BasePool := (.leaf ⟨((-7895, -160, -2440), (1504,
    6185,
    -5272), (1928, -5480, -5879)), 4, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0229 : BasePool := (.leaf ⟨((-6017, 5240, 2156), (-3080,
    -385,
    -7660), (-4756, -6380, 2233)), 4, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0230 : BasePool := (.node gPool6p66_pool66_part_0228
    gPool6p66_pool66_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0231 : BasePool := (.leaf ⟨((-3455, -4372, 6104), (-3860,
    -4729, -5572), (6440, -5180, -65)), 4, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0232 : BasePool := (.leaf ⟨((575, -7736, -2852), (-7640,
    575,
    -3100), (3100, 2852, -7111)), 4, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0233 : BasePool := (.node gPool6p66_pool66_part_0231
    gPool6p66_pool66_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0234 : BasePool := (.node gPool6p66_pool66_part_0230
    gPool6p66_pool66_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0235 : BasePool := (.node gPool6p66_pool66_part_0227
    gPool6p66_pool66_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0236 : BasePool := (.leaf ⟨((1505, -4060,
    -7040), (7556, 3335, -308), (2992, -6380, 4319)), 2, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0237 : BasePool := (.leaf ⟨((-5951, 5240, -2332),
    (5368, 3905, -4924), (-2020, -5060, -6215)), 4, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0238 : BasePool := (.node gPool6p66_pool66_part_0236
    gPool6p66_pool66_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0239 : BasePool := (.leaf ⟨((-7777, -2320,
    -1564), (-1120, 6815, -4540), (2564, -4060, -6727)), 1, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0240 : BasePool := (.leaf ⟨((-1849, 5060,
    -6268), (-5732, -5345, -2624), (-5660, 3760, 4705)), 1, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0241 : BasePool := (.node gPool6p66_pool66_part_0239
    gPool6p66_pool66_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0242 : BasePool := (.node gPool6p66_pool66_part_0238
    gPool6p66_pool66_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0243 : BasePool := (.leaf ⟨((4865, 5960, -3020), (-1736,
    4735, 6548), (6452, -3220, 4039)), 2, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0244 : BasePool := (.leaf ⟨((-5215, 640, 6380), (-5120,
    4535, -4640), (-3860, -6880, -2465)), 3, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0245 : BasePool := (.node gPool6p66_pool66_part_0243
    gPool6p66_pool66_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0246 : BasePool := (.leaf ⟨((-7745, 2360, -1660), (2440,
    7895, -160), (1540, -640, -8095)), 4, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0247 : BasePool := (.leaf ⟨((-6017, -5240, -2156), (3080,
    -385, -7660), (4756, -6380, 2233)), 1, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0248 : BasePool := (.node gPool6p66_pool66_part_0246
    gPool6p66_pool66_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0249 : BasePool := (.node gPool6p66_pool66_part_0245
    gPool6p66_pool66_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0250 : BasePool := (.node gPool6p66_pool66_part_0242
    gPool6p66_pool66_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0251 : BasePool := (.node gPool6p66_pool66_part_0235
    gPool6p66_pool66_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0252 : BasePool := (.node gPool6p66_pool66_part_0220
    gPool6p66_pool66_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0253 : BasePool := (.node gPool6p66_pool66_part_0189
    gPool6p66_pool66_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0254 : BasePool := (.node gPool6p66_pool66_part_0126
    gPool6p66_pool66_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0255 : BasePool := (.leaf ⟨((5575, -3668, 4876), (-6100,
    -3199,
    4568), (-140, -6680, -4865)), 1, 5, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0256 : BasePool := (.leaf ⟨((575, 7736, 2852), (7640,
    575,
    -3100),
    (-3100, 2852, -7111)), 1, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0257 : BasePool := (.node gPool6p66_pool66_part_0255
    gPool6p66_pool66_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0258 : BasePool := (.leaf ⟨((4577, -3760, 5764), (6880,
    2335,
    -3940), (164, 6980, 4423)), 2, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0259 : BasePool := (.leaf ⟨((1375, 2576, -7732), (7360,
    2975, 2300),
    (3500, -7268, -1799)), 4, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0260 : BasePool := (.node gPool6p66_pool66_part_0258
    gPool6p66_pool66_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0261 : BasePool := (.node gPool6p66_pool66_part_0257
    gPool6p66_pool66_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0262 : BasePool := (.leaf ⟨((-2233, -6380, 4756), (4060,
    3335, 6380), (-6844, 4060, 2233)), 4, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0263 : BasePool := (.leaf ⟨((6905, 140, -4540), (-3940,
    4295,
    -5860), (2260, 7060, 3655)), 1, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0264 : BasePool := (.node gPool6p66_pool66_part_0262
    gPool6p66_pool66_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0265 : BasePool := (.leaf ⟨((-1725, -126, 8082), (7650,
    2643,
    1674), (-2610, 7830, -435)), 0, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0266 : BasePool := (.leaf ⟨((599, 7400, 3632), (232,
    3625,
    -7424),
    (-8240, 640, 55)), 1, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0267 : BasePool := (.node gPool6p66_pool66_part_0265
    gPool6p66_pool66_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0268 : BasePool := (.node gPool6p66_pool66_part_0264
    gPool6p66_pool66_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0269 : BasePool := (.node gPool6p66_pool66_part_0261
    gPool6p66_pool66_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0270 : BasePool := (.leaf ⟨((7169, 200, -4108), (-2792,
    -5825, -5156), (-3020, 5860, -4985)), 1, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0271 : BasePool := (.leaf ⟨((-5887, 4280, -3916), (1160,
    6335, 5180), (5684, 3140, -5113)), 1, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0272 : BasePool := (.node gPool6p66_pool66_part_0270
    gPool6p66_pool66_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0273 : BasePool := (.leaf ⟨((-6335, 1816, 4988),
    (-1160, 7105, -4060), (-5180, -3812, -5191)), 2, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0274 : BasePool := (.leaf ⟨((-385, -7660, -3080),
    (-6380, 2233, -4756), (5240, 2156, -6017)), 2, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0275 : BasePool := (.node gPool6p66_pool66_part_0273
    gPool6p66_pool66_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0276 : BasePool := (.node gPool6p66_pool66_part_0272
    gPool6p66_pool66_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0277 : BasePool := (.leaf ⟨((7169,
    -200, 4108), (2792, -5825, -5156), (3020, 5860, -4985)), 4, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0278 : BasePool := (.leaf ⟨((2135, -88,
    -7984), (-5080, -6391, -1288), (-6160, 5240, -1705)), 1, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0279 : BasePool := (.node gPool6p66_pool66_part_0277
    gPool6p66_pool66_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0280 : BasePool := (.leaf ⟨((2015,
    8000, 500), (-5200, 1697, -6196), (-6100, 1196, 5447)), 1, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0281 : BasePool := (.leaf ⟨((5545, -5456,
    -2792), (3760, 55, 7360), (-4840, -6208, 2519)), 1, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0282 : BasePool := (.node gPool6p66_pool66_part_0280
    gPool6p66_pool66_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0283 : BasePool := (.node gPool6p66_pool66_part_0279
    gPool6p66_pool66_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0284 : BasePool := (.node gPool6p66_pool66_part_0276
    gPool6p66_pool66_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0285 : BasePool := (.node gPool6p66_pool66_part_0269
    gPool6p66_pool66_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0286 : BasePool := (.leaf ⟨((8135, 932, 1124), (1180,
    -449,
    -8168), (-860, 8200, -575)), 1, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0287 : BasePool := (.leaf ⟨((7225, -1436, 3748), (3140,
    -2785, -7120), (2500, 7648, -1889)), 1, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0288 : BasePool := (.node gPool6p66_pool66_part_0286
    gPool6p66_pool66_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0289 : BasePool := (.leaf ⟨((-6265, 4100, 3500), (1180,
    -4193, 7024), (5260, 5824, 2593)), 1, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0290 : BasePool := (.leaf ⟨((-6815, -4676, 32), (-4060,
    5945, 4060), (-2320, 3332, -7199)), 2, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0291 : BasePool := (.node gPool6p66_pool66_part_0289
    gPool6p66_pool66_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0292 : BasePool := (.node gPool6p66_pool66_part_0288
    gPool6p66_pool66_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0293 : BasePool := (.leaf ⟨((1735, 6796, -4372), (-7340,
    -545, -3760), (-3380, 4672, 5921)), 2, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0294 : BasePool := (.leaf ⟨((2465, -7216, -3188), (-4640,
    1375, -6700), (6380, 3788, -3641)), 2, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0295 : BasePool := (.node gPool6p66_pool66_part_0293
    gPool6p66_pool66_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0296 : BasePool := (.leaf ⟨((-3335, -1820, 7340), (4060,
    6337, 3416), (-6380, 4984, -1663)), 2, 5, 15,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0297 : BasePool := (.leaf ⟨((385, -8020, -1960), (7060,
    1337, -4084), (4280, -1484, 6913)), 4, 5, 15,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0298 : BasePool := (.node gPool6p66_pool66_part_0296
    gPool6p66_pool66_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0299 : BasePool := (.node gPool6p66_pool66_part_0295
    gPool6p66_pool66_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0300 : BasePool := (.node gPool6p66_pool66_part_0292
    gPool6p66_pool66_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0301 : BasePool := (.leaf ⟨((1975, -6784, -4288), (640,
    4535, -6880), (8000, 1312,
    1609)), 4, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0302 : BasePool := (.leaf ⟨((4735, 6548, 1736), (-3220,
    4039, -6452), (-5960, 3020, 4865)),
    4, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0303 : BasePool := (.node gPool6p66_pool66_part_0301
    gPool6p66_pool66_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0304 : BasePool := (.leaf ⟨((589, -8170, 1102), (2698,
    1235,
    7714), (-7790, -190, 2755)),
    3, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0305 : BasePool := (.leaf ⟨((-4865, -4340, 5080), (1780,
    5215, 6160), (-6440, 4720, -2135)), 1, 0,
    14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0306 : BasePool := (.node gPool6p66_pool66_part_0304
    gPool6p66_pool66_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0307 : BasePool := (.node gPool6p66_pool66_part_0303
    gPool6p66_pool66_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0308 : BasePool := (.leaf ⟨((-575, -5800, 5860), (-8200,
    1015, 200), (-860, -5800,
    -5825)), 3, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0309 : BasePool := (.leaf ⟨((-1705, -7160, -3760),
    (-5240,
    3905, -5060), (6160, 1340,
    -5345)), 3, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0310 : BasePool := (.node gPool6p66_pool66_part_0308
    gPool6p66_pool66_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0311 : BasePool := (.leaf ⟨((-8163, -1266, -270), (-990,
    4995, 6510), (-834, 6462,
    -5085)), 0, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0312 : BasePool := (.leaf ⟨((3885, -4158, 5994), (-4590,
    3885, 5670), (-5670, -5994,
    -483)), 0, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0313 : BasePool := (.node gPool6p66_pool66_part_0311
    gPool6p66_pool66_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0314 : BasePool := (.node gPool6p66_pool66_part_0310
    gPool6p66_pool66_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0315 : BasePool := (.node gPool6p66_pool66_part_0307
    gPool6p66_pool66_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0316 : BasePool := (.node gPool6p66_pool66_part_0300
    gPool6p66_pool66_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0317 : BasePool := (.node gPool6p66_pool66_part_0285
    gPool6p66_pool66_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0318 : BasePool := (.leaf ⟨((3265, 5800, -4900),
    (-7400, 3625, -640), (1700, 4640, 6625)), 2, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0319 : BasePool := (.leaf ⟨((-2541, 3510, -7038), (-7830,
    -435, 2610), (738, 7470, 3459)), 0, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0320 : BasePool := (.node gPool6p66_pool66_part_0318
    gPool6p66_pool66_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0321 : BasePool := (.leaf ⟨((5085, 1494, -6342), (-5370,
    5517, -3006), (3690, 5970, 4365)), 0, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0322 : BasePool := (.leaf ⟨((1725, 8082, -126), (2610,
    -435,
    7830), (7650, -1674, -2643)), 0, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0323 : BasePool := (.node gPool6p66_pool66_part_0321
    gPool6p66_pool66_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0324 : BasePool := (.node gPool6p66_pool66_part_0320
    gPool6p66_pool66_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0325 : BasePool := (.leaf ⟨((435, -7470, 3510),
    (-2610, -3459, -7038), (7830, -738, -2541)), 0, 6, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0326 : BasePool := (.leaf ⟨((-1025, -8140, 1000),
    (140, -1025, -8200), (8200, -1000, 265)), 3, 0, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0327 : BasePool := (.node gPool6p66_pool66_part_0325
    gPool6p66_pool66_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0328 : BasePool := (.leaf ⟨((-861, -7290,
    -3798), (-7830, -435, 2610), (-2502, 3870, -6861)), 0, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0329 : BasePool := (.leaf ⟨((-189, -7098,
    -4230), (-3402, -3789, 6510), (-7530, 1890, -2835)), 0, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0330 : BasePool := (.node gPool6p66_pool66_part_0328
    gPool6p66_pool66_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0331 : BasePool := (.node gPool6p66_pool66_part_0327
    gPool6p66_pool66_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0332 : BasePool := (.node gPool6p66_pool66_part_0324
    gPool6p66_pool66_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0333 : BasePool := (.leaf ⟨((-4255, -4540, -5440), (932,
    -6649, 4820), (-7024, 1868, 3935)), 1, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0334 : BasePool := (.leaf ⟨((575, -7900, 2360), (4252,
    2311,
    6700), (-7064, 748, 4225)), 1, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0335 : BasePool := (.node gPool6p66_pool66_part_0333
    gPool6p66_pool66_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0336 : BasePool := (.leaf ⟨((-6535, -4060, 3020), (-4196,
    7105, 472), (-2828, -1160, -7679)), 1, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0337 : BasePool := (.leaf ⟨((1601, -1960, 7868), (5432,
    -5695, -2524), (6020, 5660, 185)), 1, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0338 : BasePool := (.node gPool6p66_pool66_part_0336
    gPool6p66_pool66_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0339 : BasePool := (.node gPool6p66_pool66_part_0335
    gPool6p66_pool66_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0340 : BasePool := (.leaf ⟨((1193, -7624, 2960), (4024,
    -2057, -6920), (7120, 2440, 3415)), 1, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0341 : BasePool := (.leaf ⟨((-3361, 6548, -3760), (-3380,
    -4985, -5660), (-6752, -764, 4705)), 1, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0342 : BasePool := (.node gPool6p66_pool66_part_0340
    gPool6p66_pool66_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0343 : BasePool := (.leaf ⟨((-7175, -4100, -140), (-388,
    959, -8200), (4084, -7112, -1025)), 1, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0344 : BasePool := (.leaf ⟨((-959, -4988, 6520), (7420,
    -3335, -1460), (3512, 5684, 4865)), 1, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0345 : BasePool := (.node gPool6p66_pool66_part_0343
    gPool6p66_pool66_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0346 : BasePool := (.node gPool6p66_pool66_part_0342
    gPool6p66_pool66_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0347 : BasePool := (.node gPool6p66_pool66_part_0339
    gPool6p66_pool66_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0348 : BasePool := (.node gPool6p66_pool66_part_0332
    gPool6p66_pool66_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0349 : BasePool := (.leaf ⟨((-5767, -5044, -3100), (844,
    3583, -7400), (5860, -5480,
    -1985)), 1, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0350 : BasePool := (.leaf ⟨((-6401, -5132, 1000), (-1420,
    185, -8140), (5032, -6476,
    -1025)), 1, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0351 : BasePool := (.node gPool6p66_pool66_part_0349
    gPool6p66_pool66_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0352 : BasePool := (.leaf ⟨((1337, 1484, -8020), (-4084,
    -6913, -1960), (-7060,
    4280, -385)), 1, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0353 : BasePool := (.leaf ⟨((377, -8236, -580), (-2764,
    -673, 7760), (-7780, -160,
    -2785)), 1, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0354 : BasePool := (.node gPool6p66_pool66_part_0352
    gPool6p66_pool66_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0355 : BasePool := (.node gPool6p66_pool66_part_0351
    gPool6p66_pool66_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0356 : BasePool := (.leaf ⟨((-97, 4196, -7120), (-7804,
    2297, 1460),
    (2720, 6740, 3935)), 1, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0357 : BasePool := (.leaf ⟨((-1375, -8128, 596), (400,
    -671,
    -8228), (8140,
    -1340, 505)), 1, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0358 : BasePool := (.node gPool6p66_pool66_part_0356
    gPool6p66_pool66_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0359 : BasePool := (.leaf ⟨((-5335, -3520, 5240), (640,
    -7127, -4136), (6280,
    -2264, 4873)), 1, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0360 : BasePool := (.leaf ⟨((-1535, -2408, 7756), (8120,
    -319, 1508), (-140, 7900,
    2425)), 1, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0361 : BasePool := (.node gPool6p66_pool66_part_0359
    gPool6p66_pool66_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0362 : BasePool := (.node gPool6p66_pool66_part_0358
    gPool6p66_pool66_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0363 : BasePool := (.node gPool6p66_pool66_part_0355
    gPool6p66_pool66_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0364 : BasePool := (.leaf ⟨((2015, -6100, -5200), (-7540,
    377,
    -3364), (2720, 5564, -5473)), 1, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0365 : BasePool := (.leaf ⟨((-2425, -724, 7868), (140,
    8225,
    800),
    (-7900, 368, -2401)), 1, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0366 : BasePool := (.node gPool6p66_pool66_part_0364
    gPool6p66_pool66_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0367 : BasePool := (.leaf ⟨((1865, 7952, -1264), (-7280,
    1111,
    -3752), (-3440, 1960, 7255)), 1, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0368 : BasePool := (.leaf ⟨((1705, 496, -8072), (3760,
    7255,
    1240),
    (7160, -3928, 1271)), 1, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0369 : BasePool := (.node gPool6p66_pool66_part_0367
    gPool6p66_pool66_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0370 : BasePool := (.node gPool6p66_pool66_part_0366
    gPool6p66_pool66_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0371 : BasePool := (.leaf ⟨((1375, -2576, 7732), (-7360,
    2975, 2300), (-3500, -7268, -1799)), 1, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0372 : BasePool := (.leaf ⟨((-7735, -16, 2912), (1040,
    -7735,
    2720), (2720, 2912, 7241)), 1, 5, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0373 : BasePool := (.node gPool6p66_pool66_part_0371
    gPool6p66_pool66_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0374 : BasePool := (.leaf ⟨((-3335, -5684, -4988),
    (-1460,
    -4865, 6520), (-7420, 3512, 959)), 1, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0375 : BasePool := (.leaf ⟨((-8135, -1460, -20), (1420,
    -7937,
    1816), (-340, 1784, 8063)), 1, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0376 : BasePool := (.node gPool6p66_pool66_part_0374
    gPool6p66_pool66_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0377 : BasePool := (.node gPool6p66_pool66_part_0373
    gPool6p66_pool66_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0378 : BasePool := (.node gPool6p66_pool66_part_0370
    gPool6p66_pool66_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0379 : BasePool := (.node gPool6p66_pool66_part_0363
    gPool6p66_pool66_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0380 : BasePool := (.node gPool6p66_pool66_part_0348
    gPool6p66_pool66_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0381 : BasePool := (.node gPool6p66_pool66_part_0317
    gPool6p66_pool66_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0382 : BasePool := (.leaf ⟨((-2345, 5632, -5576), (7040,
    4151, 1232), (3640, -4400, -5975)), 1, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0383 : BasePool := (.leaf ⟨((7415, 3416, -1288), (1960,
    -6185, -5120), (-3080, 4288, -6359)), 1, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0384 : BasePool := (.node gPool6p66_pool66_part_0382
    gPool6p66_pool66_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0385 : BasePool := (.leaf ⟨((4295, -4348, 5564), (-5860,
    1439, 5648), (-3940, -6880, -2335)), 1, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0386 : BasePool := (.leaf ⟨((-4025, -7196, -572), (3140,
    -2335, 7280), (-6500, 3328, 3871)), 1, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0387 : BasePool := (.node gPool6p66_pool66_part_0385
    gPool6p66_pool66_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0388 : BasePool := (.node gPool6p66_pool66_part_0384
    gPool6p66_pool66_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0389 : BasePool := (.leaf ⟨((-959, 6520, 4988), (3512,
    4865,
    -5684), (-7420, 1460, -3335)), 2, 2,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0390 : BasePool := (.leaf ⟨((3017, -4480, 6256), (5120,
    6185, 1960), (-5744, 3160, 5033)), 2, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0391 : BasePool := (.node gPool6p66_pool66_part_0389
    gPool6p66_pool66_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0392 : BasePool := (.leaf ⟨((833, -7420, 3544), (4540,
    3385,
    6020), (-6856, 1340, 4417)), 2, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0393 : BasePool := (.leaf ⟨((-3745, 7340, 640), (-5684,
    -3335, 4988), (4688, 1820, 6559)), 2, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0394 : BasePool := (.node gPool6p66_pool66_part_0392
    gPool6p66_pool66_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0395 : BasePool := (.node gPool6p66_pool66_part_0391
    gPool6p66_pool66_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0396 : BasePool := (.node gPool6p66_pool66_part_0388
    gPool6p66_pool66_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0397 : BasePool := (.leaf ⟨((1505, -7840, 2140), (976,
    2335,
    7868), (-8068, -1180, 1351)),
    2, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0398 : BasePool := (.leaf ⟨((-185, -5660, 6020), (2524,
    5695, 5432), (-7868, 1960, 1601)), 2, 2,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0399 : BasePool := (.node gPool6p66_pool66_part_0397
    gPool6p66_pool66_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0400 : BasePool := (.leaf ⟨((1865, -3760, 7120), (1616,
    -6985, -4112), (7888, 2320, -841)), 2,
    2, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0401 : BasePool := (.leaf ⟨((3529, -7472, -160), (7120,
    3415, -2440), (2272, 904, 7895)), 2, 4, 1,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0402 : BasePool := (.node gPool6p66_pool66_part_0400
    gPool6p66_pool66_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0403 : BasePool := (.node gPool6p66_pool66_part_0399
    gPool6p66_pool66_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0404 : BasePool := (.leaf ⟨((-673, -8236, 160), (-2764,
    377,
    7780), (-7760, 580, -2785)), 2,
    4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0405 : BasePool := (.leaf ⟨((4729, -6572, -1660), (6700,
    4225, 2360), (-1028, -2696, 7745)), 2, 4, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0406 : BasePool := (.node gPool6p66_pool66_part_0404
    gPool6p66_pool66_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0407 : BasePool := (.leaf ⟨((-1415, -6380, 5060), (-2068,
    5249, 6040), (-7876, -232, -2495)), 2, 4,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0408 : BasePool := (.leaf ⟨((-6719, -4808, -220), (-1000,
    1025, 8140), (-4708, 6644, -1415)), 2, 4, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0409 : BasePool := (.node gPool6p66_pool66_part_0407
    gPool6p66_pool66_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0410 : BasePool := (.node gPool6p66_pool66_part_0406
    gPool6p66_pool66_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0411 : BasePool := (.node gPool6p66_pool66_part_0403
    gPool6p66_pool66_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0412 : BasePool := (.node gPool6p66_pool66_part_0396
    gPool6p66_pool66_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0413 : BasePool := (.leaf ⟨((-1535, 7756, 2408), (-140,
    2425, -7900),
    (-8120, -1508, -319)), 2, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0414 : BasePool := (.leaf ⟨((65, -2044, 8008), (-1540,
    7865,
    2020), (-8120,
    -1508, -319)), 2, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0415 : BasePool := (.node gPool6p66_pool66_part_0413
    gPool6p66_pool66_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0416 : BasePool := (.leaf ⟨((2135, -7984, 88), (-6160,
    -1705, -5240), (5080,
    1288, -6391)), 2, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0417 : BasePool := (.leaf ⟨((-6265, -2956, -4508), (5260,
    -4865, -4120), (-1180,
    -5992, 5569)), 2, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0418 : BasePool := (.node gPool6p66_pool66_part_0416
    gPool6p66_pool66_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0419 : BasePool := (.node gPool6p66_pool66_part_0415
    gPool6p66_pool66_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0420 : BasePool := (.leaf ⟨((1985, -7972, 904), (-3620,
    -1721,
    -7228), (7160, 1340, -3905)), 2, 5, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0421 : BasePool := (.leaf ⟨((7735, 1552, -2464), (-2320,
    7511,
    -2552), (1760, 3080, 7465)), 2, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0422 : BasePool := (.node gPool6p66_pool66_part_0420
    gPool6p66_pool66_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0423 : BasePool := (.leaf ⟨((-7265, 1312, 3716), (-80,
    -7841,
    2612), (3940, 2260, 6905)), 2, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0424 : BasePool := (.leaf ⟨((-5335, 5960, 2080), (-4280,
    -5417, 4544),
    (4640, 1856, 6583)), 2, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0425 : BasePool := (.node gPool6p66_pool66_part_0423
    gPool6p66_pool66_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0426 : BasePool := (.node gPool6p66_pool66_part_0422
    gPool6p66_pool66_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0427 : BasePool := (.node gPool6p66_pool66_part_0419
    gPool6p66_pool66_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0428 : BasePool := (.leaf ⟨((6815, -580, -4640),
    (2780, 7097, 3196), (3760, -4196, 6047)), 2, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0429 : BasePool := (.leaf ⟨((-3335, -4988, 5684), (7420,
    -959, 3512), (-1460, 6520, 4865)), 2, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0430 : BasePool := (.node gPool6p66_pool66_part_0428
    gPool6p66_pool66_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0431 : BasePool := (.leaf ⟨((2015, 500, -8000), (-6100,
    5447, -1196), (5200, 6196, 1697)), 2, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0432 : BasePool := (.leaf ⟨((1015, 5800, -5800), (6440,
    -4183,
    -3056), (-5080, -4144, -5033)), 2, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0433 : BasePool := (.node gPool6p66_pool66_part_0431
    gPool6p66_pool66_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0434 : BasePool := (.node gPool6p66_pool66_part_0430
    gPool6p66_pool66_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0435 : BasePool := (.leaf ⟨((-7265, -3200, 2300),
    (-80, -4703, -6796), (3940, -5996, 4103)), 2, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0436 : BasePool := (.leaf ⟨((2345, -7040, -3640),
    (-5632, -4151, 4400), (-5576, 1232, -5975)), 3, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0437 : BasePool := (.node gPool6p66_pool66_part_0435
    gPool6p66_pool66_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0438 : BasePool := (.leaf ⟨((6217, 1856,
    -5120), (-1856, -6583, -4640), (-5120, 4640, -4535)), 3, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0439 : BasePool := (.leaf ⟨((-1025, -8200,
    -140), (-7112, 959, -4100), (4084, -388, -7175)), 3, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0440 : BasePool := (.node gPool6p66_pool66_part_0438
    gPool6p66_pool66_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0441 : BasePool := (.node gPool6p66_pool66_part_0437
    gPool6p66_pool66_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0442 : BasePool := (.node gPool6p66_pool66_part_0434
    gPool6p66_pool66_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0443 : BasePool := (.node gPool6p66_pool66_part_0427
    gPool6p66_pool66_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0444 : BasePool := (.node gPool6p66_pool66_part_0412
    gPool6p66_pool66_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0445 : BasePool := (.leaf ⟨((4729, -6028, 3100), (1420,
    -2815, -7640), (6628, 4904, -575)), 3, 1,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0446 : BasePool := (.leaf ⟨((-4031, 7160, 892), (-7192,
    -3905, -1156), (-580, -1340, 8135)), 3, 2, 1,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0447 : BasePool := (.node gPool6p66_pool66_part_0445
    gPool6p66_pool66_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0448 : BasePool := (.leaf ⟨((5945, -140, -5740), (-5684,
    1025, -5912), (812, 8200, 641)), 3, 2, 3,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0449 : BasePool := (.leaf ⟨((2233, -7660, -2156), (6380,
    385, 5240), (-4756, -3080, 6017)), 3, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0450 : BasePool := (.node gPool6p66_pool66_part_0448
    gPool6p66_pool66_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0451 : BasePool := (.node gPool6p66_pool66_part_0447
    gPool6p66_pool66_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0452 : BasePool := (.leaf ⟨((1609, 8000, 1312), (-4288,
    1975, -6784), (-6880, 640, 4535)), 3, 2, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0453 : BasePool := (.leaf ⟨((2015, 7540, 2720), (-3284,
    3335, -6812), (-7312, 580, 3809)), 3, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0454 : BasePool := (.node gPool6p66_pool66_part_0452
    gPool6p66_pool66_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0455 : BasePool := (.leaf ⟨((-1495, -6440, -4960),
    (-7976,
    2135, -368), (1568, 4720, -6601)), 3, 2, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0456 : BasePool := (.leaf ⟨((1537, -7540, 3016), (7540,
    185,
    -3380), (3016, 3380, 6913)), 3, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0457 : BasePool := (.node gPool6p66_pool66_part_0455
    gPool6p66_pool66_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0458 : BasePool := (.node gPool6p66_pool66_part_0454
    gPool6p66_pool66_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0459 : BasePool := (.node gPool6p66_pool66_part_0451
    gPool6p66_pool66_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0460 : BasePool := (.leaf ⟨((3871, 6500, 3328), (572,
    -4025,
    7196), (7280, -3140, -2335)),
    3, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0461 : BasePool := (.leaf ⟨((-2233, 7900, 956), (4060,
    1985,
    -6920), (-6844, -1400, -4417)), 3, 2,
    18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0462 : BasePool := (.node gPool6p66_pool66_part_0460
    gPool6p66_pool66_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0463 : BasePool := (.leaf ⟨((5855, 5740, 1040), (-5684,
    5945, -812), (-1312, -140, 8159)), 3, 2,
    20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0464 : BasePool := (.leaf ⟨((4823, 6136, 2720), (-6664,
    4777, 1040), (-800, -2800, 7735)), 3, 4, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0465 : BasePool := (.node gPool6p66_pool66_part_0463
    gPool6p66_pool66_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0466 : BasePool := (.node gPool6p66_pool66_part_0462
    gPool6p66_pool66_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0467 : BasePool := (.leaf ⟨((-3415, 6520, -3760), (4232,
    -1751, -6880), (-6224, -4768,
    -2615)), 3, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0468 : BasePool := (.leaf ⟨((-3935, 6572, -3104), (-6220,
    -4871, -2428), (-3760, 1180,
    7265)), 3, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0469 : BasePool := (.node gPool6p66_pool66_part_0467
    gPool6p66_pool66_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0470 : BasePool := (.leaf ⟨((1735, -3844, 7108), (8060,
    1345, -1240), (-580, 7192,
    4031)), 3, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0471 : BasePool := (.leaf ⟨((-4295, 6668, -2324), (7060,
    4001, -1568), (-140, -2800,
    -7775)), 3, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0472 : BasePool := (.node gPool6p66_pool66_part_0470
    gPool6p66_pool66_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0473 : BasePool := (.node gPool6p66_pool66_part_0469
    gPool6p66_pool66_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0474 : BasePool := (.node gPool6p66_pool66_part_0466
    gPool6p66_pool66_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0475 : BasePool := (.node gPool6p66_pool66_part_0459
    gPool6p66_pool66_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0476 : BasePool := (.leaf ⟨((-4865, -5428, -3896), (6580,
    -4729, -1628), (-1160, -4060, 7105)), 3, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0477 : BasePool := (.leaf ⟨((-5545, -5912, 1616), (-6040,
    5641, -88), (-1040, -1240, -8105)), 3, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0478 : BasePool := (.node gPool6p66_pool66_part_0476
    gPool6p66_pool66_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0479 : BasePool := (.leaf ⟨((-1535, -6580, -4760),
    (-6580, 3847, -3196), (4760, 3196, -5953)), 3, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0480 : BasePool := (.leaf ⟨((-2465, -1420, 7760),
    (-2668, 7801, 580), (-7424, -2332, -2785)), 4, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0481 : BasePool := (.node gPool6p66_pool66_part_0479
    gPool6p66_pool66_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0482 : BasePool := (.node gPool6p66_pool66_part_0478
    gPool6p66_pool66_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0483 : BasePool := (.leaf ⟨((-2815,
    -5720, 5260), (6712, -4609, -1420), (3916, 3788, 6215)), 4, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0484 : BasePool := (.leaf ⟨((377, 8236,
    580), (2764, -673, 7760), (7780, -160, -2785)), 4, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0485 : BasePool := (.node gPool6p66_pool66_part_0483
    gPool6p66_pool66_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0486 : BasePool := (.leaf ⟨((97, -7804,
    2720), (-4196, 2297, 6740), (-7120, -1460, -3935)), 4, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0487 : BasePool := (.leaf ⟨((-7255, -3440,
    1960), (-1264, -1865, -7952), (3752, -7280, 1111)), 4, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0488 : BasePool := (.node gPool6p66_pool66_part_0486
    gPool6p66_pool66_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0489 : BasePool := (.node gPool6p66_pool66_part_0485
    gPool6p66_pool66_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0490 : BasePool := (.node gPool6p66_pool66_part_0482
    gPool6p66_pool66_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0491 : BasePool := (.leaf ⟨((1193, 7120, 4024), (2960,
    3415,
    -6920), (-7624, 2440, -2057)), 4, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0492 : BasePool := (.leaf ⟨((-3625, -4640, 5800), (6304,
    -5335, -328), (3928, 4280, 5879)), 4, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0493 : BasePool := (.node gPool6p66_pool66_part_0491
    gPool6p66_pool66_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0494 : BasePool := (.leaf ⟨((2111, -6500, 4648), (6748,
    4025, 2564), (-4280, 3140, 6335)), 4, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0495 : BasePool := (.leaf ⟨((71,
    -8060, 1828), (-5828, -1345, -5704), (5860, -1240, -5695)), 4, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0496 : BasePool := (.node gPool6p66_pool66_part_0494
    gPool6p66_pool66_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0497 : BasePool := (.node gPool6p66_pool66_part_0493
    gPool6p66_pool66_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0498 : BasePool := (.leaf ⟨((-3233, -6880, -3244), (2320,
    2465, -7540), (7244, -3860, 967)), 4, 2, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0499 : BasePool := (.leaf ⟨((5569, -5992, -1180), (4120,
    4865, -5260), (4508, 2956, 6265)), 4, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0500 : BasePool := (.node gPool6p66_pool66_part_0498
    gPool6p66_pool66_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0501 : BasePool := (.leaf ⟨((-5975, 4400, -3640), (1232,
    -4151, -7040), (-5576, -5632, 2345)), 4, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0502 : BasePool := (.leaf ⟨((4169, 6208, 3520), (3520,
    -5335, 5240), (6208, -1144, -5335)), 4, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0503 : BasePool := (.node gPool6p66_pool66_part_0501
    gPool6p66_pool66_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0504 : BasePool := (.node gPool6p66_pool66_part_0500
    gPool6p66_pool66_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0505 : BasePool := (.node gPool6p66_pool66_part_0497
    gPool6p66_pool66_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0506 : BasePool := (.node gPool6p66_pool66_part_0490
    gPool6p66_pool66_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0507 : BasePool := (.node gPool6p66_pool66_part_0475
    gPool6p66_pool66_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0508 : BasePool := (.node gPool6p66_pool66_part_0444
    gPool6p66_pool66_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0509 : BasePool := (.node gPool6p66_pool66_part_0381
    gPool6p66_pool66_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p66_pool66_part_0510 : BasePool := (.node gPool6p66_pool66_part_0254
    gPool6p66_pool66_part_0509)

/-- Generated certificate root. -/
noncomputable def pool66 : BasePool := gPool6p66_pool66_part_0510

theorem pool66_ok : poolValid 19 29 dirs19 dirs29 pool66 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
