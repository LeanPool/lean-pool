/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p69 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool69` for the quad geo pool6p69 case. -/
noncomputable abbrev gPool6p69_pool69_part_0000 : BasePool := (.leaf ⟨((-1207, -7760, 2576), (-80,
    2615, 7840), (-8176, 1120, -457)), 3, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0001 : BasePool := (.leaf ⟨((-3071, 6440, -4172), (7672,
    2495,
    -1796), (-140, -4540, -6905)), 3, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0002 : BasePool := (.node gPool6p69_pool69_part_0000
    gPool6p69_pool69_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0003 : BasePool := (.leaf ⟨((7367, 1180, -3556), (3140,
    2335, 7280), (2044, -7840, 1633)), 3, 3, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0004 : BasePool := (.leaf ⟨((1985, -7160, 3620), (7400,
    193,
    -3676), (3100, 4124, 6457)), 3, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0005 : BasePool := (.node gPool6p69_pool69_part_0003
    gPool6p69_pool69_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0006 : BasePool := (.node gPool6p69_pool69_part_0002
    gPool6p69_pool69_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0007 : BasePool := (.leaf ⟨((7465, -2464, -2552),
    (1760, 7735, -2320), (3080, 1552, 7511)), 3, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0008 : BasePool := (.leaf ⟨((7585, 2192, -2444), (2080,
    -7969, -692), (-2540, 20, -7865)), 3, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0009 : BasePool := (.node gPool6p69_pool69_part_0007
    gPool6p69_pool69_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0010 : BasePool := (.leaf ⟨((385, -8020, 1960), (7060,
    1337, 4084), (-4280, 1484, 6913)), 3, 6, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0011 : BasePool := (.leaf ⟨((2593, -7540, -2176), (4780,
    3335,
    -5860), (6224, 580, 5407)), 4, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0012 : BasePool := (.node gPool6p69_pool69_part_0010
    gPool6p69_pool69_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0013 : BasePool := (.node gPool6p69_pool69_part_0009
    gPool6p69_pool69_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0014 : BasePool := (.node gPool6p69_pool69_part_0006
    gPool6p69_pool69_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0015 : BasePool := (.leaf ⟨((-8033, -580, 1856),
    (-860, 8135, -1180), (-1744, -1340, -7967)), 4, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0016 : BasePool := (.leaf ⟨((-6215, -2836, 4652),
    (2540, 4735, 6280), (-4820, 6152, -2689)), 4, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0017 : BasePool := (.node gPool6p69_pool69_part_0015
    gPool6p69_pool69_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0018 : BasePool := (.leaf ⟨((8095, -412, 1616),
    (1660, 2759, -7612), (-160, 7780, 2785)), 4, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0019 : BasePool := (.leaf ⟨((-4345, -4564, 5348), (-6860,
    1375, -4400), (1540, -6752, -4511)), 1, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0020 : BasePool := (.node gPool6p69_pool69_part_0018
    gPool6p69_pool69_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0021 : BasePool := (.node gPool6p69_pool69_part_0017
    gPool6p69_pool69_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0022 : BasePool := (.leaf ⟨((4169, 3520,
    -6208), (-6208, 5335, -1144), (3520, 5240, 5335)), 3, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0023 : BasePool := (.leaf ⟨((4639, -6020, -3248),
    (6748, 3385, 3364), (-1120, -4540, 6815)), 1, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0024 : BasePool := (.node gPool6p69_pool69_part_0022
    gPool6p69_pool69_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0025 : BasePool := (.leaf ⟨((-5975, 3640, -4400),
    (-5576, -2345, 5632), (1232, 7040, 4151)), 1, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0026 : BasePool := (.leaf ⟨((-5855, 5684, 1312), (5740,
    5945, -140), (-1040, 812, -8159)), 3, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0027 : BasePool := (.node gPool6p69_pool69_part_0025
    gPool6p69_pool69_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0028 : BasePool := (.node gPool6p69_pool69_part_0024
    gPool6p69_pool69_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0029 : BasePool := (.node gPool6p69_pool69_part_0021
    gPool6p69_pool69_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0030 : BasePool := (.node gPool6p69_pool69_part_0014
    gPool6p69_pool69_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0031 : BasePool := (.leaf ⟨((545,
    -5216, -6388), (-3760, -5855, 4460), (-7340, 2612, -2759)), 3, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0032 : BasePool := (.leaf ⟨((-8135,
    1340, -580), (1156, 3905, -7192), (-892, -7160, -4031)), 4, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0033 : BasePool := (.node gPool6p69_pool69_part_0031
    gPool6p69_pool69_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0034 : BasePool := (.leaf ⟨((-3745, 4688, 5684), (640,
    6559,
    -4988), (-7340, -1820, -3335)), 1, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0035 : BasePool := (.leaf ⟨((-4105, 3160, -6440), (440,
    -7295, -3860), (-7160, -2260, 3455)), 4, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0036 : BasePool := (.node gPool6p69_pool69_part_0034
    gPool6p69_pool69_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0037 : BasePool := (.node gPool6p69_pool69_part_0033
    gPool6p69_pool69_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0038 : BasePool := (.leaf ⟨((-6215, -5060, 2020), (-860,
    3937, 7216), (-5380, 5216, -3487)), 1, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0039 : BasePool := (.leaf ⟨((-6335, 4840, 2180), (4280,
    6665, -2360), (-3140, -680, -7615)), 2, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0040 : BasePool := (.node gPool6p69_pool69_part_0038
    gPool6p69_pool69_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0041 : BasePool := (.leaf ⟨((-1985, 7400, 3100), (1400,
    -2825, 7640), (7900, 2360, -575)), 3, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0042 : BasePool := (.leaf ⟨((4865, -6220, 2440), (1460,
    3935, 7120), (-6520, -3760, 3415)), 2, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0043 : BasePool := (.node gPool6p69_pool69_part_0041
    gPool6p69_pool69_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0044 : BasePool := (.node gPool6p69_pool69_part_0040
    gPool6p69_pool69_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0045 : BasePool := (.node gPool6p69_pool69_part_0037
    gPool6p69_pool69_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0046 : BasePool := (.leaf ⟨((-1985, -7400, -3100),
    (-1400,
    -2825, 7640), (-7900, 2360,
    -575)), 2, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0047 : BasePool := (.leaf ⟨((2349, 7482, 2610), (6282,
    -99,
    -5370), (-4830, 3510, -5715)),
    0, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0048 : BasePool := (.node gPool6p69_pool69_part_0046
    gPool6p69_pool69_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0049 : BasePool := (.leaf ⟨((5715, 3654, -4722), (5370,
    -6003, 1854), (-2610, -4350,
    -6525)), 0, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0050 : BasePool := (.leaf ⟨((1485, -8070, -990), (4950,
    99,
    6618), (-6450, -1782, 4851)),
    0, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0051 : BasePool := (.node gPool6p69_pool69_part_0049
    gPool6p69_pool69_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0052 : BasePool := (.node gPool6p69_pool69_part_0048
    gPool6p69_pool69_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0053 : BasePool := (.leaf ⟨((-867, 7794, 2610), (-7650,
    -1725, 2610), (3006,
    -2142, 7395)), 0, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0054 : BasePool := (.leaf ⟨((-4509, -3690, 5862), (3210,
    5085, 5670), (-6138, 5370,
    -1341)), 0, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0055 : BasePool := (.node gPool6p69_pool69_part_0053
    gPool6p69_pool69_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0056 : BasePool := (.leaf ⟨((-2115, -7830, 1590), (7914,
    -1827, 1530), (-1098,
    1914, 7965)), 0, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0057 : BasePool := (.leaf ⟨((-3891, -162, -7290), (162,
    8259, -270), (7290, -270,
    -3885)), 0, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0058 : BasePool := (.node gPool6p69_pool69_part_0056
    gPool6p69_pool69_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0059 : BasePool := (.node gPool6p69_pool69_part_0055
    gPool6p69_pool69_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0060 : BasePool := (.node gPool6p69_pool69_part_0052
    gPool6p69_pool69_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0061 : BasePool := (.node gPool6p69_pool69_part_0045
    gPool6p69_pool69_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0062 : BasePool := (.node gPool6p69_pool69_part_0030
    gPool6p69_pool69_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0063 : BasePool := (.leaf ⟨((4365, 3006, -6342),
    (-5970, 5517, -1494), (3690, 5370, 5085)), 0, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0064 : BasePool := (.leaf ⟨((3555, -3102, 6786), (-2610,
    6525, 4350), (-6990, -4014, 1827)), 0, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0065 : BasePool := (.node gPool6p69_pool69_part_0063
    gPool6p69_pool69_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0066 : BasePool := (.leaf ⟨((5249, -2668, 5800),
    (-4780, 3335, 5860), (-4232, -7076, 575)), 2, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0067 : BasePool := (.leaf ⟨((-5921, 4372, -3760), (3380,
    -1735, -7340), (-4672, -6796, -545)), 2, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0068 : BasePool := (.node gPool6p69_pool69_part_0066
    gPool6p69_pool69_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0069 : BasePool := (.node gPool6p69_pool69_part_0065
    gPool6p69_pool69_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0070 : BasePool := (.leaf ⟨((2825, 7640,
    -1400), (-4504, 2825, 6328), (6328, -1400, 5129)), 2, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0071 : BasePool := (.leaf ⟨((2401, -800, 7868),
    (-368, -8225, -724), (7900, -140, -2425)), 2, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0072 : BasePool := (.node gPool6p69_pool69_part_0070
    gPool6p69_pool69_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0073 : BasePool := (.leaf ⟨((-5887, 3080,
    -4916), (-5800, -3265, 4900), (-116, 6940, 4487)), 2, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0074 : BasePool := (.leaf ⟨((-5281, -4780,
    4192), (-692, -4985, -6556), (6320, -4540, 2785)), 2, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0075 : BasePool := (.node gPool6p69_pool69_part_0073
    gPool6p69_pool69_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0076 : BasePool := (.node gPool6p69_pool69_part_0072
    gPool6p69_pool69_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0077 : BasePool := (.node gPool6p69_pool69_part_0069
    gPool6p69_pool69_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0078 : BasePool := (.leaf ⟨((2975, -7360, -2300), (-6256,
    -3745, 3892), (-4508, 340, -6919)), 2, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0079 : BasePool := (.leaf ⟨((-6217, 5120, -1856), (-5120,
    -4535, 4640), (1856, 4640, 6583)), 2, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0080 : BasePool := (.node gPool6p69_pool69_part_0078
    gPool6p69_pool69_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0081 : BasePool := (.leaf ⟨((2615, 7760, 1120), (7504,
    -2135, -2728), (-2272, 1880, -7721)), 2, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0082 : BasePool := (.leaf ⟨((-2689, -7060, 3352), (7148,
    -3655, -1964), (3160, 2260, 7295)), 2, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0083 : BasePool := (.node gPool6p69_pool69_part_0081
    gPool6p69_pool69_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0084 : BasePool := (.node gPool6p69_pool69_part_0080
    gPool6p69_pool69_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0085 : BasePool := (.leaf ⟨((3625, 7360, -1000), (1856,
    -1975, -7808), (-7192, 3200, -2519)), 2, 3,
    9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0086 : BasePool := (.leaf ⟨((-3905, -5060, 5240), (4924,
    -6215, -2332), (5368, 2020, 5951)), 2, 3, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0087 : BasePool := (.node gPool6p69_pool69_part_0085
    gPool6p69_pool69_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0088 : BasePool := (.leaf ⟨((1865, 7280, -3440), (7952,
    -1111, 1960), (1264, -3752, -7255)), 2, 4,
    2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0089 : BasePool := (.leaf ⟨((-3103, -6496, 4060), (1904,
    -4897, -6380), (7420, -1460, 3335)), 2, 4, 5,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0090 : BasePool := (.node gPool6p69_pool69_part_0088
    gPool6p69_pool69_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0091 : BasePool := (.node gPool6p69_pool69_part_0087
    gPool6p69_pool69_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0092 : BasePool := (.node gPool6p69_pool69_part_0084
    gPool6p69_pool69_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0093 : BasePool := (.node gPool6p69_pool69_part_0077
    gPool6p69_pool69_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0094 : BasePool := (.leaf ⟨((967, 3244, -7540), (7244,
    3233,
    2320), (3860,
    -6880, -2465)), 2, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0095 : BasePool := (.leaf ⟨((-2015, -8000, 500), (-5200,
    1697, 6196), (-6100, 1196,
    -5447)), 2, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0096 : BasePool := (.node gPool6p69_pool69_part_0094
    gPool6p69_pool69_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0097 : BasePool := (.leaf ⟨((7745, -2884, 88), (1540,
    4345,
    6860), (-2440, -6412,
    4609)), 2, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0098 : BasePool := (.leaf ⟨((2815, 7732, 776), (-3020,
    1849,
    -7468), (-7160, 2260, 3455)),
    2, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0099 : BasePool := (.node gPool6p69_pool69_part_0097
    gPool6p69_pool69_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0100 : BasePool := (.node gPool6p69_pool69_part_0096
    gPool6p69_pool69_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0101 : BasePool := (.leaf ⟨((-1145, 5572, 5996), (6940,
    3871, -2272), (-4340, 4720,
    -5215)), 2, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0102 : BasePool := (.leaf ⟨((65, 6104, 5572), (-6440,
    -3455,
    3860), (5180, -4372, 4729)),
    2, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0103 : BasePool := (.node gPool6p69_pool69_part_0101
    gPool6p69_pool69_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0104 : BasePool := (.leaf ⟨((8105, -1576, -368), (1240,
    7255, -3760), (1040, 3632, 7351)),
    2, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0105 : BasePool := (.leaf ⟨((4735, 6280, 2540), (-1000,
    3713, -7316), (-6700, 3884, 2887)), 2, 5,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0106 : BasePool := (.node gPool6p69_pool69_part_0104
    gPool6p69_pool69_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0107 : BasePool := (.node gPool6p69_pool69_part_0103
    gPool6p69_pool69_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0108 : BasePool := (.node gPool6p69_pool69_part_0100
    gPool6p69_pool69_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0109 : BasePool := (.leaf ⟨((1985, 6920, 4060), (1400,
    -4417, 6844), (7900,
    -956, -2233)), 2, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0110 : BasePool := (.leaf ⟨((2815, 3448, -6964), (-1880,
    7489, 2948), (7540, 580,
    3335)), 2, 6, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0111 : BasePool := (.node gPool6p69_pool69_part_0109
    gPool6p69_pool69_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0112 : BasePool := (.leaf ⟨((-1985, 904, -7972), (-7160,
    -3905, 1340), (-3620,
    7228, 1721)), 2, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0113 : BasePool := (.leaf ⟨((-6215, 5380, 860), (-2020,
    -3487, 7216), (5060, 5216,
    3937)), 2, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0114 : BasePool := (.node gPool6p69_pool69_part_0112
    gPool6p69_pool69_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0115 : BasePool := (.node gPool6p69_pool69_part_0111
    gPool6p69_pool69_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0116 : BasePool := (.leaf ⟨((7609, 212, 3220), (500,
    -8225,
    -640), (3188,
    784, -7585)), 3, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0117 : BasePool := (.leaf ⟨((1697, 6196, -5200), (-1196,
    5447, 6100), (8000, -500,
    2015)), 3, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0118 : BasePool := (.node gPool6p69_pool69_part_0116
    gPool6p69_pool69_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0119 : BasePool := (.leaf ⟨((55, -7360, 3760), (6208,
    2519,
    4840), (-5456, 2792,
    5545)), 3, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0120 : BasePool := (.leaf ⟨((1375, 4400, -6860), (6272,
    3871, 3740), (5204, -5828, -2695)),
    3, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0121 : BasePool := (.node gPool6p69_pool69_part_0119
    gPool6p69_pool69_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0122 : BasePool := (.node gPool6p69_pool69_part_0118
    gPool6p69_pool69_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0123 : BasePool := (.node gPool6p69_pool69_part_0115
    gPool6p69_pool69_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0124 : BasePool := (.node gPool6p69_pool69_part_0108
    gPool6p69_pool69_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0125 : BasePool := (.node gPool6p69_pool69_part_0093
    gPool6p69_pool69_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0126 : BasePool := (.node gPool6p69_pool69_part_0062
    gPool6p69_pool69_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0127 : BasePool := (.leaf ⟨((8191, -1012, -440),
    (-1100, -7225, -3860), (88, 3884, -7295)), 3, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0128 : BasePool := (.leaf ⟨((8233, -256, -680), (256,
    -6217, 5440), (-680, -5440, -6185)), 3, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0129 : BasePool := (.node gPool6p69_pool69_part_0127
    gPool6p69_pool69_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0130 : BasePool := (.leaf ⟨((4865, -6680, 140),
    (-4568, -3199, 6100), (-4876, -3668, -5575)), 3, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0131 : BasePool := (.leaf ⟨((-6913, 1960, -4084),
    (4280, 385, -7060), (-1484, -8020, -1337)), 3, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0132 : BasePool := (.node gPool6p69_pool69_part_0130
    gPool6p69_pool69_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0133 : BasePool := (.node gPool6p69_pool69_part_0129
    gPool6p69_pool69_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0134 : BasePool := (.leaf ⟨((-7081,
    3760, -2008), (-4208, -5545, 4456), (680, 4840, 6665)), 3, 2, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0135 : BasePool := (.leaf ⟨((4343, -4760,
    -5176), (-5800, 1015, -5800), (3976, 6680, -2807)), 3, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0136 : BasePool := (.node gPool6p69_pool69_part_0134
    gPool6p69_pool69_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0137 : BasePool := (.leaf ⟨((-4991,
    6440, -1388), (-2488, -3455, -7084), (-6100, -3860, 4025)), 3, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0138 : BasePool := (.leaf ⟨((-3871,
    -7280, 572), (3328, -2335, -7196), (6500, -3140, 4025)), 3, 2, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0139 : BasePool := (.node gPool6p69_pool69_part_0137
    gPool6p69_pool69_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0140 : BasePool := (.node gPool6p69_pool69_part_0136
    gPool6p69_pool69_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0141 : BasePool := (.node gPool6p69_pool69_part_0133
    gPool6p69_pool69_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0142 : BasePool := (.leaf ⟨((4487, 6940, 116), (-4900,
    3265,
    -5800), (-4916, 3080, 5887)), 3, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0143 : BasePool := (.leaf ⟨((-8033, 1700, -944), (580,
    -1735, -8060), (-1856, -7900, 1567)), 3, 2, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0144 : BasePool := (.node gPool6p69_pool69_part_0142
    gPool6p69_pool69_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0145 : BasePool := (.leaf ⟨((6601, -4720, -1568), (368,
    -2135, 7976), (-4960, -6440, -1495)), 3, 3, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0146 : BasePool := (.leaf ⟨((1337, 8020, 1484), (7060,
    -385,
    -4280), (-4084, 1960, -6913)), 3, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0147 : BasePool := (.node gPool6p69_pool69_part_0145
    gPool6p69_pool69_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0148 : BasePool := (.node gPool6p69_pool69_part_0144
    gPool6p69_pool69_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0149 : BasePool := (.leaf ⟨((385, -7660, -3080), (3244,
    -2695, 7108), (-7592, -1540, 2881)), 3, 3,
    20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0150 : BasePool := (.leaf ⟨((1751, 6880, 4232), (-4768,
    -2615, 6224), (6520, -3760, 3415)), 3, 3, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0151 : BasePool := (.node gPool6p69_pool69_part_0149
    gPool6p69_pool69_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0152 : BasePool := (.leaf ⟨((-3497, 6896, 2920), (5104,
    4553, -4640), (-5480, -160, -6185)), 3, 4,
    2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0153 : BasePool := (.leaf ⟨((-967, -6644, 4820), (5356,
    3167, 5440), (-6220, 3760, 3935)), 3, 4, 10,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0154 : BasePool := (.node gPool6p69_pool69_part_0152
    gPool6p69_pool69_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0155 : BasePool := (.node gPool6p69_pool69_part_0151
    gPool6p69_pool69_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0156 : BasePool := (.node gPool6p69_pool69_part_0148
    gPool6p69_pool69_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0157 : BasePool := (.node gPool6p69_pool69_part_0141
    gPool6p69_pool69_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0158 : BasePool := (.leaf ⟨((7361, -3548, -1240), (-1700,
    -5575, 5860),
    (-3352, -4964, -5695)), 3, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0159 : BasePool := (.leaf ⟨((-319, -1508, 8120), (-7900,
    2425, 140),
    (-2408, -7756, -1535)), 3, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0160 : BasePool := (.node gPool6p69_pool69_part_0158
    gPool6p69_pool69_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0161 : BasePool := (.leaf ⟨((1375, 4400, -6860), (6752,
    -4511,
    -1540), (-4564, -5348, -4345)), 3, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0162 : BasePool := (.leaf ⟨((-6089, 5552, 640), (-5200,
    -5975,
    2360), (2048, 1336, 7895)), 3, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0163 : BasePool := (.node gPool6p69_pool69_part_0161
    gPool6p69_pool69_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0164 : BasePool := (.node gPool6p69_pool69_part_0160
    gPool6p69_pool69_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0165 : BasePool := (.leaf ⟨((-1505, 7040, 4060),
    (-2992, -4319, 6380), (7556, -308, 3335)), 3, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0166 : BasePool := (.leaf ⟨((-7895, 1928, 1504), (-2440,
    -5879, -5272), (-160, -5480, 6185)), 3, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0167 : BasePool := (.node gPool6p69_pool69_part_0165
    gPool6p69_pool69_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0168 : BasePool := (.leaf ⟨((5335, -640, 6280), (3520,
    7127, -2264), (-5240, 4136, 4873)), 3, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0169 : BasePool := (.leaf ⟨((1025, -4808, 6644), (1000,
    6719,
    4708), (-8140, 220, 1415)), 3, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0170 : BasePool := (.node gPool6p69_pool69_part_0168
    gPool6p69_pool69_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0171 : BasePool := (.node gPool6p69_pool69_part_0167
    gPool6p69_pool69_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0172 : BasePool := (.node gPool6p69_pool69_part_0164
    gPool6p69_pool69_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0173 : BasePool := (.leaf ⟨((-3335, -6964,
    -2948), (7540, -2815, -1880), (580, -3448, 7489)), 3, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0174 : BasePool := (.leaf ⟨((6185, -2720, 4760),
    (2720, 7753, 896), (-4760, 896, 6697)), 3, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0175 : BasePool := (.node gPool6p69_pool69_part_0173
    gPool6p69_pool69_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0176 : BasePool := (.leaf ⟨((-1015, 7192, 3944),
    (-5080, 2569, -5992), (-6440, -3160, 4105)), 3, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0177 : BasePool := (.leaf ⟨((6815, -4292, 1856),
    (3620, 6919, 2708), (-2960, -1420, 7585)), 3, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0178 : BasePool := (.node gPool6p69_pool69_part_0176
    gPool6p69_pool69_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0179 : BasePool := (.node gPool6p69_pool69_part_0175
    gPool6p69_pool69_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0180 : BasePool := (.leaf ⟨((1025,
    -7112, -4084), (8200, 959, 388), (140, -4100, 7175)), 3, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0181 : BasePool := (.leaf ⟨((1415, 7876,
    -2068), (5060, -2495, -6040), (-6380, -232, -5249)), 3, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0182 : BasePool := (.node gPool6p69_pool69_part_0180
    gPool6p69_pool69_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0183 : BasePool := (.leaf ⟨((-4535,
    -6784, 1312), (-640, 1975, 8000), (-6880, 4288, -1609)), 3, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0184 : BasePool := (.leaf ⟨((-6815, 4640,
    580), (-3760, -6047, 4196), (2780, 3196, 7097)), 3, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0185 : BasePool := (.node gPool6p69_pool69_part_0183
    gPool6p69_pool69_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0186 : BasePool := (.node gPool6p69_pool69_part_0182
    gPool6p69_pool69_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0187 : BasePool := (.node gPool6p69_pool69_part_0179
    gPool6p69_pool69_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0188 : BasePool := (.node gPool6p69_pool69_part_0172
    gPool6p69_pool69_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0189 : BasePool := (.node gPool6p69_pool69_part_0157
    gPool6p69_pool69_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0190 : BasePool := (.leaf ⟨((-2825, -1400, 7640), (-7400,
    -1985, -3100), (2360, -7900, -575)), 2,
    0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0191 : BasePool := (.leaf ⟨((-1827, -6786, 4350), (-4350,
    -2925, -6390), (6786, -3702, -2925)), 0, 1,
    1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0192 : BasePool := (.node gPool6p69_pool69_part_0190
    gPool6p69_pool69_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0193 : BasePool := (.leaf ⟨((-6003, -3654, -4350),
    (-5370,
    5715, 2610), (1854, 4722, -6525)), 0,
    1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0194 : BasePool := (.leaf ⟨((-2541, -7038, 3510), (738,
    3459, 7470), (-7830, 2610, -435)), 0, 1, 6,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0195 : BasePool := (.node gPool6p69_pool69_part_0193
    gPool6p69_pool69_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0196 : BasePool := (.node gPool6p69_pool69_part_0192
    gPool6p69_pool69_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0197 : BasePool := (.leaf ⟨((-2551, 7832, -680), (6040,
    1495, -5440), (-5032, -2176, -6185)),
    2, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0198 : BasePool := (.leaf ⟨((-6335, -4280, 3140), (-4648,
    2111, -6500), (2564, -6748, -4025)), 2,
    1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0199 : BasePool := (.node gPool6p69_pool69_part_0197
    gPool6p69_pool69_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0200 : BasePool := (.leaf ⟨((1025, 140, 8200), (4084,
    -7175,
    -388), (7112, 4100, -959)), 2, 2,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0201 : BasePool := (.leaf ⟨((8225, 368, 724), (-800,
    2401,
    7868), (140, -7900, 2425)), 2, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0202 : BasePool := (.node gPool6p69_pool69_part_0200
    gPool6p69_pool69_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0203 : BasePool := (.node gPool6p69_pool69_part_0199
    gPool6p69_pool69_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0204 : BasePool := (.node gPool6p69_pool69_part_0196
    gPool6p69_pool69_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0205 : BasePool := (.leaf ⟨((2335, -5564, 5648), (3940,
    -4295, -5860), (6880, 4348, 1439)),
    2, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0206 : BasePool := (.leaf ⟨((-4225, 6100, -3640), (5908,
    5369, 2140), (3944, -1508, -7105)), 3, 1,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0207 : BasePool := (.node gPool6p69_pool69_part_0205
    gPool6p69_pool69_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0208 : BasePool := (.leaf ⟨((5613, 5634, 2250), (5310,
    -6045, 1890), (2934, 162, -7725)), 0, 1,
    5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0209 : BasePool := (.leaf ⟨((1079, -5440, -6128), (8128,
    1495, 104), (1040, -6040, 5545)), 2, 2, 19,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0210 : BasePool := (.node gPool6p69_pool69_part_0208
    gPool6p69_pool69_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0211 : BasePool := (.node gPool6p69_pool69_part_0207
    gPool6p69_pool69_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0212 : BasePool := (.leaf ⟨((199, 7820, 2668), (-2668,
    -2465, 7424), (7820, -1040, 2465)),
    3, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0213 : BasePool := (.leaf ⟨((5369, 6100, 1508), (-5908,
    4225, 3944), (2140, -3640, 7105)), 3, 3,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0214 : BasePool := (.node gPool6p69_pool69_part_0212
    gPool6p69_pool69_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0215 : BasePool := (.leaf ⟨((4735, -3500, -5800), (-6700,
    -1375, -4640), (1000, 7360, -3625)), 2,
    0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0216 : BasePool := (.leaf ⟨((4865, 6220, -2440), (-1460,
    3935, 7120), (6520, -3760, 3415)), 3, 0, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0217 : BasePool := (.node gPool6p69_pool69_part_0215
    gPool6p69_pool69_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0218 : BasePool := (.node gPool6p69_pool69_part_0214
    gPool6p69_pool69_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0219 : BasePool := (.node gPool6p69_pool69_part_0211
    gPool6p69_pool69_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0220 : BasePool := (.node gPool6p69_pool69_part_0204
    gPool6p69_pool69_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0221 : BasePool := (.leaf ⟨((-2925, 6390, 4350), (5478,
    4995, -3654),
    (-5454, 1590, -6003)), 0, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0222 : BasePool := (.leaf ⟨((8205, -990, -90), (-738,
    -5565,
    -6066), (666,
    6030, -5613)), 0, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0223 : BasePool := (.node gPool6p69_pool69_part_0221
    gPool6p69_pool69_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0224 : BasePool := (.leaf ⟨((5729, 1072, -5860), (-5440,
    4255, -4540),
    (2428, 7004, 3655)), 3, 1, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0225 : BasePool := (.leaf ⟨((2495, -5060, -6040), (-7876,
    -1415, -2068),
    (232, 6380, -5249)), 3, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0226 : BasePool := (.node gPool6p69_pool69_part_0224
    gPool6p69_pool69_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0227 : BasePool := (.node gPool6p69_pool69_part_0223
    gPool6p69_pool69_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0228 : BasePool := (.leaf ⟨((-6905, -4540, -140), (1796,
    -2495,
    -7672), (4172, -6440, 3071)), 3, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0229 : BasePool := (.leaf ⟨((-3935, -724, -7232), (-1460,
    8135, -20),
    (7120, 1268, -4001)), 3, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0230 : BasePool := (.node gPool6p69_pool69_part_0228
    gPool6p69_pool69_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0231 : BasePool := (.leaf ⟨((963, 1134, 8130), (5970,
    -5715,
    90),
    (5634, 5862, -1485)), 0, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0232 : BasePool := (.leaf ⟨((1975, -7360, -3200), (6976,
    -55, 4432), (-3968,
    -3760, 6199)), 3, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0233 : BasePool := (.node gPool6p69_pool69_part_0231
    gPool6p69_pool69_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0234 : BasePool := (.node gPool6p69_pool69_part_0230
    gPool6p69_pool69_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0235 : BasePool := (.node gPool6p69_pool69_part_0227
    gPool6p69_pool69_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0236 : BasePool := (.leaf ⟨((-4995, -6558, -594), (990,
    -1485, 8070), (-6510, 4806, 1683)), 0, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0237 : BasePool := (.leaf ⟨((2135, -7640, -2320), (1880,
    2815,
    -7540), (7760, 1420, 2465)), 3, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0238 : BasePool := (.node gPool6p69_pool69_part_0236
    gPool6p69_pool69_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0239 : BasePool := (.leaf ⟨((5715, -3654, 4722), (-5370,
    -6003, 1854), (2610, -4350, -6525)), 0, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0240 : BasePool := (.leaf ⟨((-2979, -5970, -4878),
    (-6930,
    4365, -1110), (3378, 3690, -6579)), 0, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0241 : BasePool := (.node gPool6p69_pool69_part_0239
    gPool6p69_pool69_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0242 : BasePool := (.node gPool6p69_pool69_part_0238
    gPool6p69_pool69_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0243 : BasePool := (.leaf ⟨((2205, 7758, 1806),
    (6510, -2835, 4230), (4590, 294, -6867)), 0, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0244 : BasePool := (.leaf ⟨((1485, -7470, 3210), (6450,
    3069, 4158), (-4950, 1758, 6381)), 0, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0245 : BasePool := (.node gPool6p69_pool69_part_0243
    gPool6p69_pool69_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0246 : BasePool := (.leaf ⟨((4365, -3270, 6210), (630,
    -7101, -4182), (6990, 2682, -3501)), 0, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0247 : BasePool := (.leaf ⟨((319, 4840, 6692), (-7192,
    3455,
    -2156), (-4060, -5740, 4345)), 2, 2, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0248 : BasePool := (.node gPool6p69_pool69_part_0246
    gPool6p69_pool69_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0249 : BasePool := (.node gPool6p69_pool69_part_0245
    gPool6p69_pool69_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0250 : BasePool := (.node gPool6p69_pool69_part_0242
    gPool6p69_pool69_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0251 : BasePool := (.node gPool6p69_pool69_part_0235
    gPool6p69_pool69_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0252 : BasePool := (.node gPool6p69_pool69_part_0220
    gPool6p69_pool69_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0253 : BasePool := (.node gPool6p69_pool69_part_0189
    gPool6p69_pool69_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0254 : BasePool := (.node gPool6p69_pool69_part_0126
    gPool6p69_pool69_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0255 : BasePool := (.leaf ⟨((-2465, -1040, 7820), (7424,
    2465, 2668), (-2668, 7820, 199)), 2, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0256 : BasePool := (.leaf ⟨((-4225, -5908, -3944), (6100,
    -5369, 1508), (-3640, -2140, 7105)), 2, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0257 : BasePool := (.node gPool6p69_pool69_part_0255
    gPool6p69_pool69_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0258 : BasePool := (.leaf ⟨((2335, 6880, -3940), (-3760,
    4577, 5764), (6980, 164, 4423)), 2, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0259 : BasePool := (.leaf ⟨((-3335, 6964, 2948), (-7540,
    -2815, -1880), (-580, -3448, 7489)), 2, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0260 : BasePool := (.node gPool6p69_pool69_part_0258
    gPool6p69_pool69_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0261 : BasePool := (.node gPool6p69_pool69_part_0257
    gPool6p69_pool69_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0262 : BasePool := (.leaf ⟨((1663, 7400, -3284), (-440,
    -3265, -7580), (-8084, 1700, -263)), 3, 3,
    8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0263 : BasePool := (.leaf ⟨((-6535, 4852, 1436), (4780,
    6689, -848), (-1660, 160, -8095)), 3, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0264 : BasePool := (.node gPool6p69_pool69_part_0262
    gPool6p69_pool69_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0265 : BasePool := (.leaf ⟨((-3935, -7024, -1868),
    (-5440,
    4255, -4540), (4820, -932, -6649)), 3, 6, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0266 : BasePool := (.leaf ⟨((-2111, 6500, 4648), (-6748,
    -4025, 2564), (4280, -3140, 6335)), 3, 3, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0267 : BasePool := (.node gPool6p69_pool69_part_0265
    gPool6p69_pool69_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0268 : BasePool := (.node gPool6p69_pool69_part_0264
    gPool6p69_pool69_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0269 : BasePool := (.node gPool6p69_pool69_part_0261
    gPool6p69_pool69_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0270 : BasePool := (.leaf ⟨((-5545, -104, 6128), (-6040,
    1495, -5440), (-1040,
    -8128, -1079)), 3, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0271 : BasePool := (.leaf ⟨((4365, 3270, -6210), (-630,
    -7101, -4182), (-6990,
    2682, -3501)), 0, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0272 : BasePool := (.node gPool6p69_pool69_part_0270
    gPool6p69_pool69_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0273 : BasePool := (.leaf ⟨((4735, 680, -6740), (1000,
    8063,
    1516), (6700,
    -1684, 4537)), 3, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0274 : BasePool := (.leaf ⟨((-6335, -4840, -2180),
    (-4280,
    6665, -2360), (3140,
    -680, -7615)), 3, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0275 : BasePool := (.node gPool6p69_pool69_part_0273
    gPool6p69_pool69_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0276 : BasePool := (.node gPool6p69_pool69_part_0272
    gPool6p69_pool69_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0277 : BasePool := (.leaf ⟨((2115, -666, 7962), (3270,
    7587,
    -234),
    (-7290, 3210, 2205)), 0, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0278 : BasePool := (.leaf ⟨((4365, -3006, 6342), (5970,
    5517, -1494),
    (-3690, 5370, 5085)), 0, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0279 : BasePool := (.node gPool6p69_pool69_part_0277
    gPool6p69_pool69_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0280 : BasePool := (.leaf ⟨((319, -8120, 1508), (-2408,
    -1535,
    -7756), (7900, -140, -2425)), 2, 3, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0281 : BasePool := (.leaf ⟨((4487, -6940, -116), (4900,
    3265,
    -5800), (4916, 3080, 5887)), 2, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0282 : BasePool := (.node gPool6p69_pool69_part_0280
    gPool6p69_pool69_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0283 : BasePool := (.node gPool6p69_pool69_part_0279
    gPool6p69_pool69_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0284 : BasePool := (.node gPool6p69_pool69_part_0276
    gPool6p69_pool69_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0285 : BasePool := (.node gPool6p69_pool69_part_0269
    gPool6p69_pool69_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0286 : BasePool := (.leaf ⟨((5215,
    5488, -3316), (-5120, 991, -6412), (-3860, 6100, 4025)), 2, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0287 : BasePool := (.leaf ⟨((-3905, 5060,
    -5240), (-4924, -6215, -2332), (-5368, 2020, 5951)), 3, 2, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0288 : BasePool := (.node gPool6p69_pool69_part_0286
    gPool6p69_pool69_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0289 : BasePool := (.leaf ⟨((1015,
    7928, 2104), (-8120, 1271, -872), (-1160, -1960, 7945)), 3, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0290 : BasePool := (.leaf ⟨((2335, -6880,
    3940), (3760, 4577, 5764), (-6980, 164, 4423)), 3, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0291 : BasePool := (.node gPool6p69_pool69_part_0289
    gPool6p69_pool69_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0292 : BasePool := (.node gPool6p69_pool69_part_0288
    gPool6p69_pool69_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0293 : BasePool := (.leaf ⟨((2615,
    -4640, 6320), (-6880, -4553, -496), (3760, -5104, -5303)), 3, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0294 : BasePool := (.leaf ⟨((-5335, 328,
    -6304), (4280, -5879, -3928), (-4640, -5800, 3625)), 3, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0295 : BasePool := (.node gPool6p69_pool69_part_0293
    gPool6p69_pool69_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0296 : BasePool := (.leaf ⟨((8225,
    592, -556), (800, -6881, 4508), (-140, -4540, -6905)), 3, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0297 : BasePool := (.leaf ⟨((1485, 4950,
    -6450), (8070, -99, 1782), (990, -6618, -4851)), 0, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0298 : BasePool := (.node gPool6p69_pool69_part_0296
    gPool6p69_pool69_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0299 : BasePool := (.node gPool6p69_pool69_part_0295
    gPool6p69_pool69_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0300 : BasePool := (.node gPool6p69_pool69_part_0292
    gPool6p69_pool69_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0301 : BasePool := (.leaf ⟨((4295, 4348, 5564), (5860,
    1439,
    -5648), (-3940, 6880, -2335)), 3, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0302 : BasePool := (.leaf ⟨((1025, -140, -8200), (-4084,
    -7175, -388), (-7112, 4100, -959)), 3, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0303 : BasePool := (.node gPool6p69_pool69_part_0301
    gPool6p69_pool69_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0304 : BasePool := (.leaf ⟨((575, -5860, 5800), (860,
    5825,
    5800), (-8200, 200, 1015)), 2, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0305 : BasePool := (.leaf ⟨((6815, -4060, 2320), (3364,
    7105, 2552), (-3248, -1160, 7511)), 2, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0306 : BasePool := (.node gPool6p69_pool69_part_0304
    gPool6p69_pool69_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0307 : BasePool := (.node gPool6p69_pool69_part_0303
    gPool6p69_pool69_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0308 : BasePool := (.leaf ⟨((5795, 4978, 3154), (190,
    -4579,
    6878), (5890, -4750, -3325)), 4, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0309 : BasePool := (.leaf ⟨((185, -5660, -6020), (-4780,
    -4985, 4540), (-6740, 3380, -3385)), 4, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0310 : BasePool := (.node gPool6p69_pool69_part_0308
    gPool6p69_pool69_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0311 : BasePool := (.leaf ⟨((3935, 6220, -3760), (1460,
    -4865, -6520), (-7120, 2440, -3415)), 3, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0312 : BasePool := (.leaf ⟨((1145, -8140, -860), (-6940,
    -505, -4460), (4340, 1340, -6905)), 2, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0313 : BasePool := (.node gPool6p69_pool69_part_0311
    gPool6p69_pool69_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0314 : BasePool := (.node gPool6p69_pool69_part_0310
    gPool6p69_pool69_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0315 : BasePool := (.node gPool6p69_pool69_part_0307
    gPool6p69_pool69_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0316 : BasePool := (.node gPool6p69_pool69_part_0300
    gPool6p69_pool69_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0317 : BasePool := (.node gPool6p69_pool69_part_0285
    gPool6p69_pool69_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0318 : BasePool := (.leaf ⟨((2495, -6440, 4540), (-6040,
    1495, 5440), (-5060,
    -4960, -4255)), 4, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0319 : BasePool := (.leaf ⟨((45, -666, -8238), (1110,
    -8163,
    666), (-8190, -1110,
    45)), 0, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0320 : BasePool := (.node gPool6p69_pool69_part_0318
    gPool6p69_pool69_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0321 : BasePool := (.leaf ⟨((4365, -630, -6990), (-3270,
    7101, -2682), (6210, 4182,
    3501)), 0, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0322 : BasePool := (.leaf ⟨((-4995, 6558, 594), (-990,
    -1485, 8070), (6510, 4806, 1683)),
    0, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0323 : BasePool := (.node gPool6p69_pool69_part_0321
    gPool6p69_pool69_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0324 : BasePool := (.node gPool6p69_pool69_part_0320
    gPool6p69_pool69_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0325 : BasePool := (.leaf ⟨((4343, -5176, 4760), (-3976,
    2807, 6680), (-5800,
    -5800, -1015)), 1, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0326 : BasePool := (.leaf ⟨((4255, 5440, 4540), (-1072,
    5729, -5860), (-7004, 2428,
    3655)), 1, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0327 : BasePool := (.node gPool6p69_pool69_part_0325
    gPool6p69_pool69_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0328 : BasePool := (.leaf ⟨((7615, -2180, -2360), (2428,
    -71, 7900), (-2104, -7972,
    575)), 1, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0329 : BasePool := (.leaf ⟨((991, 5488, 6100), (5120,
    -5215,
    3860), (6412, 3316, -4025)), 1,
    1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0330 : BasePool := (.node gPool6p69_pool69_part_0328
    gPool6p69_pool69_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0331 : BasePool := (.node gPool6p69_pool69_part_0327
    gPool6p69_pool69_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0332 : BasePool := (.node gPool6p69_pool69_part_0324
    gPool6p69_pool69_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0333 : BasePool := (.leaf ⟨((3679, -7028, 2320), (5740,
    4345, 4060), (-4672,
    -196, 6815)), 1, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0334 : BasePool := (.leaf ⟨((3233, 7244, -2320), (3244,
    967,
    7540), (6880, -3860,
    -2465)), 1, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0335 : BasePool := (.node gPool6p69_pool69_part_0333
    gPool6p69_pool69_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0336 : BasePool := (.leaf ⟨((841, 7888, 2320), (-7120,
    1865,
    -3760), (-4112,
    -1616, 6985)), 1, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0337 : BasePool := (.leaf ⟨((511, -7052, -4280), (-140,
    -4295, 7060), (-8248, -364,
    -385)), 1, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0338 : BasePool := (.node gPool6p69_pool69_part_0336
    gPool6p69_pool69_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0339 : BasePool := (.node gPool6p69_pool69_part_0335
    gPool6p69_pool69_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0340 : BasePool := (.leaf ⟨((-2759, -2612, -7340), (4460,
    5855, -3760),
    (6388, -5216, -545)), 1, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0341 : BasePool := (.leaf ⟨((-5473, -5200, -3364), (2720,
    2015, -7540),
    (5564, -6100, 377)), 1, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0342 : BasePool := (.node gPool6p69_pool69_part_0340
    gPool6p69_pool69_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0343 : BasePool := (.leaf ⟨((4927, -5660, -3464), (6500,
    4985, 1100),
    (1336, -3380, 7423)), 1, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0344 : BasePool := (.leaf ⟨((3361, -3380, -6752), (6548,
    4985, 764), (3760,
    -5660, 4705)), 1, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0345 : BasePool := (.node gPool6p69_pool69_part_0343
    gPool6p69_pool69_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0346 : BasePool := (.node gPool6p69_pool69_part_0342
    gPool6p69_pool69_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0347 : BasePool := (.node gPool6p69_pool69_part_0339
    gPool6p69_pool69_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0348 : BasePool := (.node gPool6p69_pool69_part_0332
    gPool6p69_pool69_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0349 : BasePool := (.leaf ⟨((5407, 5860, 2176), (580,
    -3335, 7540), (6224, -4780, -2593)), 1, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0350 : BasePool := (.leaf ⟨((5249, -5800, -2668), (4232,
    575,
    7076), (-4780, -5860, 3335)), 1, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0351 : BasePool := (.node gPool6p69_pool69_part_0349
    gPool6p69_pool69_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0352 : BasePool := (.leaf ⟨((-2519, 4840, 6208), (2792,
    -5545,
    5456), (7360, 3760, 55)), 1, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0353 : BasePool := (.leaf ⟨((-1343, 7900, -2024), (1700,
    -1735, -7900),
    (-7976, -1700, -1343)), 1, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0354 : BasePool := (.node gPool6p69_pool69_part_0352
    gPool6p69_pool69_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0355 : BasePool := (.node gPool6p69_pool69_part_0351
    gPool6p69_pool69_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0356 : BasePool := (.leaf ⟨((1735, -8060, 580), (3844,
    1345, 7192), (-7108, -1240, 4031)), 1, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0357 : BasePool := (.leaf ⟨((-967, 3860, 7244), (-7540,
    2465,
    -2320), (-3244, -6880, 3233)), 1, 2, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0358 : BasePool := (.node gPool6p69_pool69_part_0356
    gPool6p69_pool69_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0359 : BasePool := (.leaf ⟨((-7687, 1700, 2516), (-1700,
    3265, -7400), (-2516, -7400, -2687)), 1, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0360 : BasePool := (.leaf ⟨((-5057, -6440, -1124), (6520,
    -4865, -1460), (476, -1780, 8057)), 1, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0361 : BasePool := (.node gPool6p69_pool69_part_0359
    gPool6p69_pool69_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0362 : BasePool := (.node gPool6p69_pool69_part_0358
    gPool6p69_pool69_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0363 : BasePool := (.node gPool6p69_pool69_part_0355
    gPool6p69_pool69_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0364 : BasePool := (.leaf ⟨((-4735,
    6740, 680), (-916, 185, -8212), (-6712, -4780, 641)), 1, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0365 : BasePool := (.leaf ⟨((-1985, 1960,
    7780), (7976, -385, 2132), (868, 8020, -1799)), 1, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0366 : BasePool := (.node gPool6p69_pool69_part_0364
    gPool6p69_pool69_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0367 : BasePool := (.leaf ⟨((769, 8200,
    -692), (1208, 575, 8156), (8140, -860, -1145)), 1, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0368 : BasePool := (.leaf ⟨((4985, -5860, 3020),
    (5156, 5825, 2792), (-4108, 200, 7169)), 1, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0369 : BasePool := (.node gPool6p69_pool69_part_0367
    gPool6p69_pool69_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0370 : BasePool := (.node gPool6p69_pool69_part_0366
    gPool6p69_pool69_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0371 : BasePool := (.leaf ⟨((-4735, 5960,
    -3220), (-1736, -4865, -6452), (-6548, -3020, 4039)), 1, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0372 : BasePool := (.leaf ⟨((3017, 5120,
    5744), (-4480, 6185, -3160), (-6256, -1960, 5033)), 1, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0373 : BasePool := (.node gPool6p69_pool69_part_0371
    gPool6p69_pool69_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0374 : BasePool := (.leaf ⟨((4319,
    7040, 308), (2992, -1505, -7556), (-6380, 4060, -3335)), 1, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0375 : BasePool := (.leaf ⟨((-3937, 5060,
    5216), (860, 6215, -5380), (-7216, -2020, -3487)), 1, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0376 : BasePool := (.node gPool6p69_pool69_part_0374
    gPool6p69_pool69_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0377 : BasePool := (.node gPool6p69_pool69_part_0373
    gPool6p69_pool69_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0378 : BasePool := (.node gPool6p69_pool69_part_0370
    gPool6p69_pool69_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0379 : BasePool := (.node gPool6p69_pool69_part_0363
    gPool6p69_pool69_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0380 : BasePool := (.node gPool6p69_pool69_part_0348
    gPool6p69_pool69_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0381 : BasePool := (.node gPool6p69_pool69_part_0317
    gPool6p69_pool69_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0382 : BasePool := (.leaf ⟨((-6335, 1540, 5080), (-4036,
    -6535, -3052), (3448, -4820,
    5761)), 1, 3, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0383 : BasePool := (.leaf ⟨((-967, 6644, -4820), (-5356,
    3167, 5440), (6220, 3760, 3935)),
    2, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0384 : BasePool := (.node gPool6p69_pool69_part_0382
    gPool6p69_pool69_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0385 : BasePool := (.leaf ⟨((2233, 6844, -4060), (-956,
    4417, 6920), (7900, -1400, 1985)),
    2, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0386 : BasePool := (.leaf ⟨((-5897, 904, 5720), (-5704,
    503,
    -5960), (-1000, -8200, 265)), 2, 1,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0387 : BasePool := (.node gPool6p69_pool69_part_0385
    gPool6p69_pool69_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0388 : BasePool := (.node gPool6p69_pool69_part_0384
    gPool6p69_pool69_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0389 : BasePool := (.leaf ⟨((-2825, -7400, 2360), (-6952,
    1289, -4280), (3464, -3448,
    -6665)), 2, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0390 : BasePool := (.leaf ⟨((-2345, 3640, 7040), (5576,
    5975, -1232), (-5632, 4400,
    -4151)), 2, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0391 : BasePool := (.node gPool6p69_pool69_part_0389
    gPool6p69_pool69_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0392 : BasePool := (.leaf ⟨((-1375, -7360, -3500), (8144,
    -1375, -308), (-308,
    -3500, 7481)), 2, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0393 : BasePool := (.leaf ⟨((-4417, 6020, 3544), (1340,
    -3385, 7420), (6856, 4540,
    833)), 2, 2, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0394 : BasePool := (.node gPool6p69_pool69_part_0392
    gPool6p69_pool69_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0395 : BasePool := (.node gPool6p69_pool69_part_0391
    gPool6p69_pool69_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0396 : BasePool := (.node gPool6p69_pool69_part_0388
    gPool6p69_pool69_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0397 : BasePool := (.leaf ⟨((1193, -7120, 4024), (-2960,
    3415,
    6920), (-7624, -2440, -2057)), 2, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0398 : BasePool := (.leaf ⟨((1609, 6880, -4288), (-1312,
    4535,
    6784), (8000, -640, 1975)), 2, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0399 : BasePool := (.node gPool6p69_pool69_part_0397
    gPool6p69_pool69_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0400 : BasePool := (.leaf ⟨((-1375, 8144, -308), (-7360,
    -1375,
    -3500), (-3500, -308, 7481)), 2, 5, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0401 : BasePool := (.leaf ⟨((2615, 5552, 5536), (-6320,
    -1961, 4952),
    (4640, -5800, 3625)), 2, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0402 : BasePool := (.node gPool6p69_pool69_part_0400
    gPool6p69_pool69_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0403 : BasePool := (.node gPool6p69_pool69_part_0399
    gPool6p69_pool69_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0404 : BasePool := (.leaf ⟨((-2015, 6100, -5200), (500,
    5447,
    6196), (8000, 1196, -1697)), 2, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0405 : BasePool := (.leaf ⟨((5345, 5732, -2624), (-5060,
    1849, -6268),
    (-3760, 5660, 4705)), 2, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0406 : BasePool := (.node gPool6p69_pool69_part_0404
    gPool6p69_pool69_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0407 : BasePool := (.leaf ⟨((-3415, 6152, 4336), (-6920,
    -4439, 848),
    (2960, -3280, 6985)), 2, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0408 : BasePool := (.leaf ⟨((-1535, -4760, -6580), (4760,
    -5953, 3196),
    (-6580, -3196, 3847)), 2, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0409 : BasePool := (.node gPool6p69_pool69_part_0407
    gPool6p69_pool69_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0410 : BasePool := (.node gPool6p69_pool69_part_0406
    gPool6p69_pool69_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0411 : BasePool := (.node gPool6p69_pool69_part_0403
    gPool6p69_pool69_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0412 : BasePool := (.node gPool6p69_pool69_part_0396
    gPool6p69_pool69_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0413 : BasePool := (.leaf ⟨((-2785, -6784,
    -3812), (3440, -4705, 5860), (-6980, 388, 4409)), 2, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0414 : BasePool := (.leaf ⟨((-2695, 5204,
    -5828), (-6860, 1375, 4400), (3740, 6272, 3871)), 2, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0415 : BasePool := (.node gPool6p69_pool69_part_0413
    gPool6p69_pool69_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0416 : BasePool := (.leaf ⟨((-5767,
    5044, -3100), (-844, 3583, 7400), (5860, 5480, -1985)), 3, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0417 : BasePool := (.leaf ⟨((6697, 896,
    -4760), (896, 7753, 2720), (4760, -2720, 6185)), 3, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0418 : BasePool := (.node gPool6p69_pool69_part_0416
    gPool6p69_pool69_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0419 : BasePool := (.node gPool6p69_pool69_part_0415
    gPool6p69_pool69_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0420 : BasePool := (.leaf ⟨((4639,
    -6748, 1120), (6020, 3385, -4540), (3248, 3364, 6815)), 3, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0421 : BasePool := (.leaf ⟨((5897, -4904,
    3080), (-4504, -6647, -1960), (3640, -280, -7415)), 3, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0422 : BasePool := (.node gPool6p69_pool69_part_0420
    gPool6p69_pool69_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0423 : BasePool := (.leaf ⟨((1799,
    7732, 2300), (-3500, -1375, 7360), (7268, -2576, 2975)), 3, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0424 : BasePool := (.leaf ⟨((6089, -2048,
    -5200), (640, 7895, -2360), (5552, 1336, 5975)), 3, 1, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0425 : BasePool := (.node gPool6p69_pool69_part_0423
    gPool6p69_pool69_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0426 : BasePool := (.node gPool6p69_pool69_part_0422
    gPool6p69_pool69_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0427 : BasePool := (.node gPool6p69_pool69_part_0419
    gPool6p69_pool69_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0428 : BasePool := (.leaf ⟨((-2041, -4388, -6700), (-580,
    -6815, 4640), (-7988, 1616, 1375)), 3, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0429 : BasePool := (.leaf ⟨((-5063, -3220, -5684), (3500,
    4735, -5800), (5516, -5960, -1537)), 3, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0430 : BasePool := (.node gPool6p69_pool69_part_0428
    gPool6p69_pool69_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0431 : BasePool := (.leaf ⟨((5249, 5800, -2668), (4568,
    -5825, -3676), (-4460, 860, -6905)), 3, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0432 : BasePool := (.leaf ⟨((4823, -2720, -6136), (-800,
    -7735, 2800), (-6664, -1040, -4777)), 3, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0433 : BasePool := (.node gPool6p69_pool69_part_0431
    gPool6p69_pool69_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0434 : BasePool := (.node gPool6p69_pool69_part_0430
    gPool6p69_pool69_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0435 : BasePool := (.leaf ⟨((1145, -4340, -6940), (-5996,
    -5215, 2272), (-5572, 4720, -3871)), 3, 2, 6,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0436 : BasePool := (.leaf ⟨((-1705, 3760, 7160), (496,
    -7255, 3928), (8072, 1240, 1271)), 3, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0437 : BasePool := (.node gPool6p69_pool69_part_0435
    gPool6p69_pool69_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0438 : BasePool := (.leaf ⟨((1345, -1240, -8060), (5704,
    -5695, 1828), (-5828, -5860, -71)), 3, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0439 : BasePool := (.leaf ⟨((-1439, -5860, -5648),
    (-4348,
    -4295, 5564), (-6880, 3940, -2335)), 3, 3, 6,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0440 : BasePool := (.node gPool6p69_pool69_part_0438
    gPool6p69_pool69_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0441 : BasePool := (.node gPool6p69_pool69_part_0437
    gPool6p69_pool69_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0442 : BasePool := (.node gPool6p69_pool69_part_0434
    gPool6p69_pool69_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0443 : BasePool := (.node gPool6p69_pool69_part_0427
    gPool6p69_pool69_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0444 : BasePool := (.node gPool6p69_pool69_part_0412
    gPool6p69_pool69_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0445 : BasePool := (.leaf ⟨((-2311, 6700, -4252), (748,
    -4225,
    -7064), (-7900, -2360, 575)), 3, 3, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0446 : BasePool := (.leaf ⟨((-2143, -6320, -4876),
    (-5120,
    -2785,
    5860), (-6124, 4540, -3193)), 3, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0447 : BasePool := (.node gPool6p69_pool69_part_0445
    gPool6p69_pool69_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0448 : BasePool := (.leaf ⟨((2785, 1436, 7648), (3140,
    7225,
    -2500), (-7120, 3748, 1889)), 3, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0449 : BasePool := (.leaf ⟨((1025, 4084, 7112), (-140,
    7175,
    -4100),
    (-8200, 388, 959)), 3, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0450 : BasePool := (.node gPool6p69_pool69_part_0448
    gPool6p69_pool69_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0451 : BasePool := (.node gPool6p69_pool69_part_0447
    gPool6p69_pool69_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0452 : BasePool := (.leaf ⟨((-1145, -5572, -5996),
    (-6940,
    3871, -2272), (4340, 4720, -5215)), 3, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0453 : BasePool := (.leaf ⟨((-3455, -7084, 2488), (-3860,
    4025,
    6100), (-6440, 1388, -4991)), 3, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0454 : BasePool := (.node gPool6p69_pool69_part_0452
    gPool6p69_pool69_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0455 : BasePool := (.leaf ⟨((4025, -1388, -7084), (-6100,
    -4991, -2488), (-3860, 6440, -3455)), 3, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0456 : BasePool := (.leaf ⟨((-1735, -8060, -580), (-7900,
    1567, 1856), (-1700, 944, -8033)), 3, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0457 : BasePool := (.node gPool6p69_pool69_part_0455
    gPool6p69_pool69_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0458 : BasePool := (.node gPool6p69_pool69_part_0454
    gPool6p69_pool69_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0459 : BasePool := (.node gPool6p69_pool69_part_0451
    gPool6p69_pool69_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0460 : BasePool := (.leaf ⟨((7265,
    -2300, 3200), (3940, 4103, -5996), (80, 6796, 4703)), 3, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0461 : BasePool := (.leaf ⟨((-55, -5456,
    -6208), (3760, -5545, 4840), (-7360, -2792, 2519)), 3, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0462 : BasePool := (.node gPool6p69_pool69_part_0460
    gPool6p69_pool69_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0463 : BasePool := (.leaf ⟨((5825,
    -5156, 2792), (5860, 4985, -3020), (200, 4108, 7169)), 3, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0464 : BasePool := (.leaf ⟨((-4985, 3020,
    5860), (-6100, 673, -5536), (-2500, -7664, 1823)), 3, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0465 : BasePool := (.node gPool6p69_pool69_part_0463
    gPool6p69_pool69_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0466 : BasePool := (.node gPool6p69_pool69_part_0462
    gPool6p69_pool69_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0467 : BasePool := (.leaf ⟨((1705, 8072, 496), (-7160,
    1271,
    3928), (3760, -1240, 7255)), 3, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0468 : BasePool := (.leaf ⟨((3385,
    7244, 2092), (6740, -3935, 2720), (3380, 592, -7519)), 3, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0469 : BasePool := (.node gPool6p69_pool69_part_0467
    gPool6p69_pool69_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0470 : BasePool := (.leaf ⟨((-4225,
    6700, -2360), (748, -2311, -7900), (-7064, -4252, 575)), 4, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0471 : BasePool := (.leaf ⟨((673, -8236,
    -160), (2764, 377, -7780), (7760, 580, 2785)), 4, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0472 : BasePool := (.node gPool6p69_pool69_part_0470
    gPool6p69_pool69_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0473 : BasePool := (.node gPool6p69_pool69_part_0469
    gPool6p69_pool69_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0474 : BasePool := (.node gPool6p69_pool69_part_0466
    gPool6p69_pool69_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0475 : BasePool := (.node gPool6p69_pool69_part_0459
    gPool6p69_pool69_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0476 : BasePool := (.leaf ⟨((-3167, 6644, -3760), (-5356,
    967, 6220), (5440, 4820, 3935)), 4, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0477 : BasePool := (.leaf ⟨((-5153, -6304, -1420), (4304,
    -4703, 5260), (-4820, 2540, 6215)), 4, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0478 : BasePool := (.node gPool6p69_pool69_part_0476
    gPool6p69_pool69_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0479 : BasePool := (.leaf ⟨((-3415, -6920, -2960),
    (-6152,
    4439, -3280), (4336, 848, -6985)), 4, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0480 : BasePool := (.leaf ⟨((4439, -6920, -848), (-6152,
    -3415, -4336), (3280, 2960, -6985)), 4, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0481 : BasePool := (.node gPool6p69_pool69_part_0479
    gPool6p69_pool69_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0482 : BasePool := (.node gPool6p69_pool69_part_0478
    gPool6p69_pool69_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0483 : BasePool := (.leaf ⟨((6569, -4400, -2408), (-5008,
    -5975, -2744), (-280, 3640, -7415)), 4,
    2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0484 : BasePool := (.leaf ⟨((-6185, 4760, 2720), (-3944,
    -1015, -7192), (-3808, -6680, 3031)), 4, 2,
    7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0485 : BasePool := (.node gPool6p69_pool69_part_0483
    gPool6p69_pool69_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0486 : BasePool := (.leaf ⟨((-8095, 1540, 640), (1124,
    2695,
    7732), (1232, 7660, -2849)), 4, 2, 8,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0487 : BasePool := (.leaf ⟨((377, 7540, 3364), (-5260,
    2815,
    -5720), (-6364, -1880, 4927)), 4, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0488 : BasePool := (.node gPool6p69_pool69_part_0486
    gPool6p69_pool69_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0489 : BasePool := (.node gPool6p69_pool69_part_0485
    gPool6p69_pool69_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0490 : BasePool := (.node gPool6p69_pool69_part_0482
    gPool6p69_pool69_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0491 : BasePool := (.leaf ⟨((7777, -2020, -1936), (-1540,
    -7865, 2020), (-2336, -1540,
    -7777)), 4, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0492 : BasePool := (.leaf ⟨((1799, 7780, -2132), (868,
    1985,
    7976), (8020, -1960, -385)),
    4, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0493 : BasePool := (.node gPool6p69_pool69_part_0491
    gPool6p69_pool69_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0494 : BasePool := (.leaf ⟨((-967, -3860, -7244), (7540,
    2465, -2320), (3244, -6880,
    3233)), 4, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0495 : BasePool := (.leaf ⟨((-2785, 160, 7780), (7760,
    673,
    2764), (-580, 8236, -377)), 4,
    5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0496 : BasePool := (.node gPool6p69_pool69_part_0494
    gPool6p69_pool69_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0497 : BasePool := (.node gPool6p69_pool69_part_0493
    gPool6p69_pool69_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0498 : BasePool := (.leaf ⟨((2815, -7540, 1880), (5260,
    377,
    -6364), (5720, 3364,
    4927)), 4, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0499 : BasePool := (.leaf ⟨((575, -8156, -1208), (-860,
    1145, -8140), (8200, 692, -769)), 4,
    5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0500 : BasePool := (.node gPool6p69_pool69_part_0498
    gPool6p69_pool69_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0501 : BasePool := (.leaf ⟨((-5545, -5912, -1616),
    (-6040,
    5641, 88), (1040, 1240, -8105)), 4,
    5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0502 : BasePool := (.leaf ⟨((-3655, -6044, -4292),
    (-5860,
    -575, 5800), (-4540, 5608, -4031)), 4, 5,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0503 : BasePool := (.node gPool6p69_pool69_part_0501
    gPool6p69_pool69_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0504 : BasePool := (.node gPool6p69_pool69_part_0500
    gPool6p69_pool69_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0505 : BasePool := (.node gPool6p69_pool69_part_0497
    gPool6p69_pool69_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0506 : BasePool := (.node gPool6p69_pool69_part_0490
    gPool6p69_pool69_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0507 : BasePool := (.node gPool6p69_pool69_part_0475
    gPool6p69_pool69_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0508 : BasePool := (.node gPool6p69_pool69_part_0444
    gPool6p69_pool69_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0509 : BasePool := (.node gPool6p69_pool69_part_0381
    gPool6p69_pool69_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p69_pool69_part_0510 : BasePool := (.node gPool6p69_pool69_part_0254
    gPool6p69_pool69_part_0509)

/-- Generated certificate root. -/
noncomputable def pool69 : BasePool := gPool6p69_pool69_part_0510

theorem pool69_ok : poolValid 19 29 dirs19 dirs29 pool69 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
