/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p46 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool46` for the quad geo pool6p46 case. -/
noncomputable abbrev gPool6p46_pool46Part0000 : BasePool := (.leaf ⟨((-265, 3256, -7592), (5960,
    5335, 2080), (5720, -5408, -2519)), 4, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0001 : BasePool := (.leaf ⟨((-1015, -8120, -1160), (8200,
    -1033, 56), (-200, -1144, 8183)), 4, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0002 : BasePool := (.node gPool6p46_pool46Part0000
    gPool6p46_pool46Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0003 : BasePool := (.leaf ⟨((-1495, -104, 8128), (-6040,
    5545, -1040), (-5440, -6128, -1079)), 4, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0004 : BasePool := (.leaf ⟨((7745, 892, -2744), (-1540,
    -5369, -6092), (-2440, 6220, -4865)), 4, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0005 : BasePool := (.node gPool6p46_pool46Part0003
    gPool6p46_pool46Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0006 : BasePool := (.node gPool6p46_pool46Part0002
    gPool6p46_pool46Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0007 : BasePool := (.leaf ⟨((2465, -7820,
    -1040), (6380, 2617, -4556), (4640, 556, 6817)), 4, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0008 : BasePool := (.leaf ⟨((3935, 3760, 6220),
    (-5440, -3167, 5356), (4820, -6644, 967)), 4, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0009 : BasePool := (.node gPool6p46_pool46Part0007
    gPool6p46_pool46Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0010 : BasePool := (.leaf ⟨((-3415, 7120, 2440),
    (2960, -1193, 7624), (6920, 4024, -2057)), 4, 6, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0011 : BasePool := (.leaf ⟨((-185, -916, -8212), (6740,
    4735, -680), (4780, -6712, 641)), 4, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0012 : BasePool := (.node gPool6p46_pool46Part0010
    gPool6p46_pool46Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0013 : BasePool := (.node gPool6p46_pool46Part0009
    gPool6p46_pool46Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0014 : BasePool := (.node gPool6p46_pool46Part0006
    gPool6p46_pool46Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0015 : BasePool := (.leaf ⟨((7615, 1340,
    -2920), (2180, -7673, 2164), (-2360, -2764, -7423)), 4, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0016 : BasePool := (.leaf ⟨((-3335, -5620,
    5060), (7540, -2047, 2696), (-580, 5704, 5953)), 4, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0017 : BasePool := (.node gPool6p46_pool46Part0015
    gPool6p46_pool46Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0018 : BasePool := (.leaf ⟨((4985, 2500,
    6100), (-4540, 6847, 904), (-4780, -3896, 5503)), 4, 6, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0019 : BasePool := (.leaf ⟨((-7105, 4060, 1160),
    (-1508, -319, -8120), (-3944, -7192, 1015)), 3, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0020 : BasePool := (.node gPool6p46_pool46Part0018
    gPool6p46_pool46Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0021 : BasePool := (.node gPool6p46_pool46Part0017
    gPool6p46_pool46Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0022 : BasePool := (.leaf ⟨((-5249,
    6380, -232), (2668, 2465, 7424), (5800, 4640, -3625)), 4, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0023 : BasePool := (.leaf ⟨((3335, -580,
    -7540), (7540, -377, 3364), (-580, -8236, 377)), 1, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0024 : BasePool := (.node gPool6p46_pool46Part0022
    gPool6p46_pool46Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0025 : BasePool := (.leaf ⟨((6061, -5510,
    -1102), (-4598, -5795, 3686), (-3230, -2090, -7315)), 2, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0026 : BasePool := (.leaf ⟨((1235, -4750,
    6650), (190, -6707, -4826), (8170, 874, -893)), 1, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0027 : BasePool := (.node gPool6p46_pool46Part0025
    gPool6p46_pool46Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0028 : BasePool := (.node gPool6p46_pool46Part0024
    gPool6p46_pool46Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0029 : BasePool := (.node gPool6p46_pool46Part0021
    gPool6p46_pool46Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0030 : BasePool := (.node gPool6p46_pool46Part0014
    gPool6p46_pool46Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0031 : BasePool := (.leaf ⟨((-915, 4410, 6930), (-8190,
    45,
    -1110), (-630, -6990, 4365)), 0, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0032 : BasePool := (.leaf ⟨((1485, -2190, -7830), (-3210,
    7155, -2610), (7470, 3510, 435)), 0, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0033 : BasePool := (.node gPool6p46_pool46Part0031
    gPool6p46_pool46Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0034 : BasePool := (.leaf ⟨((-7175, 4100, 140), (3500,
    6265,
    -4100), (-2140, -3500, -7175)), 4, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0035 : BasePool := (.leaf ⟨((-6531, 3042, 4050), (-5058,
    -4269, -4950), (270, -6390, 5235)), 0, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0036 : BasePool := (.node gPool6p46_pool46Part0034
    gPool6p46_pool46Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0037 : BasePool := (.node gPool6p46_pool46Part0033
    gPool6p46_pool46Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0038 : BasePool := (.leaf ⟨((2925, -2502, 7314), (-1110,
    -7875, -2250), (7650, -186, -3123)), 0, 5, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0039 : BasePool := (.leaf ⟨((3935, 6740, 2720), (-4820,
    4735, -4760), (-5440, 680, 6185)), 1, 0, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0040 : BasePool := (.node gPool6p46_pool46Part0038
    gPool6p46_pool46Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0041 : BasePool := (.leaf ⟨((1145, -4340, -6940), (-860,
    6905, -4460), (8140, 1340, 505)), 3, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0042 : BasePool := (.leaf ⟨((1495, 6440, 4960), (6040,
    2495,
    -5060), (-5440, 4540, -4255)), 3, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0043 : BasePool := (.node gPool6p46_pool46Part0041
    gPool6p46_pool46Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0044 : BasePool := (.node gPool6p46_pool46Part0040
    gPool6p46_pool46Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0045 : BasePool := (.node gPool6p46_pool46Part0037
    gPool6p46_pool46Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0046 : BasePool := (.leaf ⟨((-3935, 6740, -2720), (-4820,
    -4735, -4760), (-5440, -680,
    6185)), 3, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0047 : BasePool := (.leaf ⟨((3507, 1530, 7326), (-5274,
    -5235, 3618), (5310, -6210,
    -1245)), 0, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0048 : BasePool := (.node gPool6p46_pool46Part0046
    gPool6p46_pool46Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0049 : BasePool := (.leaf ⟨((-5715, -5862, -1134), (-90,
    -1485, 8130), (-5970,
    5634, 963)), 0, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0050 : BasePool := (.leaf ⟨((-5695, -1240, -5860),
    (-1960,
    -7255, 3440), (-5660,
    3760, 4705)), 1, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0051 : BasePool := (.node gPool6p46_pool46Part0049
    gPool6p46_pool46Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0052 : BasePool := (.node gPool6p46_pool46Part0048
    gPool6p46_pool46Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0053 : BasePool := (.leaf ⟨((-3385, 3380, 6740), (4540,
    -4985, 4780),
    (6020, 5660, 185)), 1, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0054 : BasePool := (.leaf ⟨((5345, -3760, -5060), (-6160,
    -1705, -5240),
    (1340, 7160, -3905)), 2, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0055 : BasePool := (.node gPool6p46_pool46Part0053
    gPool6p46_pool46Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0056 : BasePool := (.leaf ⟨((-8225, -800, 140), (800,
    -7735,
    2800),
    (-140, 2800, 7775)), 2, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0057 : BasePool := (.leaf ⟨((-1505, 4060, 7040), (-2140,
    -7105, 3640), (7840,
    -1160, 2345)), 2, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0058 : BasePool := (.node gPool6p46_pool46Part0056
    gPool6p46_pool46Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0059 : BasePool := (.node gPool6p46_pool46Part0055
    gPool6p46_pool46Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0060 : BasePool := (.node gPool6p46_pool46Part0052
    gPool6p46_pool46Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0061 : BasePool := (.node gPool6p46_pool46Part0045
    gPool6p46_pool46Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0062 : BasePool := (.node gPool6p46_pool46Part0030
    gPool6p46_pool46Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0063 : BasePool := (.leaf ⟨((-6905, 4340,
    -1340), (-860, 1145, 8140), (4460, 6940, -505)), 3, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0064 : BasePool := (.leaf ⟨((-185, 3380, 7540),
    (-8060, -1735, 580), (1820, -7340, 3335)), 3, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0065 : BasePool := (.node gPool6p46_pool46Part0063
    gPool6p46_pool46Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0066 : BasePool := (.leaf ⟨((265, -8200, 1000),
    (-1000, -1025, -8140), (8200, 140, -1025)), 3, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0067 : BasePool := (.leaf ⟨((-1015, 5080, 6440),
    (-1160, 6335, -5180), (-8120, -1540, -65)), 3, 0, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0068 : BasePool := (.node gPool6p46_pool46Part0066
    gPool6p46_pool46Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0069 : BasePool := (.node gPool6p46_pool46Part0065
    gPool6p46_pool46Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0070 : BasePool := (.leaf ⟨((-7677,
    -1386, -2730), (-2730, 6435, 4410), (1386, 4998, -6435)), 0, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0071 : BasePool := (.leaf ⟨((-1485, 7470,
    3210), (-2946, 2547, -7290), (-7578, -2454, 2205)), 0, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0072 : BasePool := (.node gPool6p46_pool46Part0070
    gPool6p46_pool46Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0073 : BasePool := (.leaf ⟨((-2925,
    4350, 6390), (6786, -1827, 4350), (3702, 6786, -2925)), 0, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0074 : BasePool := (.leaf ⟨((5085, -5370,
    -3690), (-1494, -5517, 5970), (-6342, -3006, -4365)), 0, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0075 : BasePool := (.node gPool6p46_pool46Part0073
    gPool6p46_pool46Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0076 : BasePool := (.node gPool6p46_pool46Part0072
    gPool6p46_pool46Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0077 : BasePool := (.node gPool6p46_pool46Part0069
    gPool6p46_pool46Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0078 : BasePool := (.leaf ⟨((2349, -1218, 7830), (-3618,
    7101, 2190), (-7050, -4050, 1485)), 0, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0079 : BasePool := (.leaf ⟨((1827, -4014, -6990), (-4350,
    -6525, 2610), (-6786, 3102, -3555)), 0, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0080 : BasePool := (.node gPool6p46_pool46Part0078
    gPool6p46_pool46Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0081 : BasePool := (.leaf ⟨((-3405, -1890, 7290), (5886,
    4323, 3870), (-4698, 6786, -435)), 0, 1, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0082 : BasePool := (.leaf ⟨((3699, 7290, -1218), (-1590,
    2115, 7830), (7218, -3270, 2349)), 0, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0083 : BasePool := (.node gPool6p46_pool46Part0081
    gPool6p46_pool46Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0084 : BasePool := (.node gPool6p46_pool46Part0080
    gPool6p46_pool46Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0085 : BasePool := (.leaf ⟨((3699, -1590, -7218), (-7290,
    -2115, -3270), (-1218, 7830, -2349)), 0, 2, 8,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0086 : BasePool := (.leaf ⟨((2349, 3270, -7218), (7830,
    -2115, 1590), (-1218, -7290, -3699)), 0, 2, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0087 : BasePool := (.node gPool6p46_pool46Part0085
    gPool6p46_pool46Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0088 : BasePool := (.leaf ⟨((2115, 5310, 5970), (-1758,
    -5715, 5706), (7794, -2730, -333)), 0, 2,
    15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0089 : BasePool := (.leaf ⟨((-1485, -7902, 1914), (2190,
    1485, 7830), (-7830, 1914, 1827)), 0, 5, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0090 : BasePool := (.node gPool6p46_pool46Part0088
    gPool6p46_pool46Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0091 : BasePool := (.node gPool6p46_pool46Part0087
    gPool6p46_pool46Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0092 : BasePool := (.node gPool6p46_pool46Part0084
    gPool6p46_pool46Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0093 : BasePool := (.node gPool6p46_pool46Part0077
    gPool6p46_pool46Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0094 : BasePool := (.leaf ⟨((4127, -3520, 6236), (-7120,
    -2785, 3140), (764,
    -6940, -4423)), 1, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0095 : BasePool := (.leaf ⟨((-4729, -6580, 1628), (5428,
    -4865, -3896), (4060,
    -1160, 7105)), 1, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0096 : BasePool := (.node gPool6p46_pool46Part0094
    gPool6p46_pool46Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0097 : BasePool := (.leaf ⟨((-809, 7840, 2488), (-1312,
    2345, -7816),
    (-8120, -1160, 1015)), 1, 2, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0098 : BasePool := (.leaf ⟨((-2815, 7640, -1420), (4904,
    575, -6628),
    (-6028, -3100, -4729)), 1, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0099 : BasePool := (.node gPool6p46_pool46Part0097
    gPool6p46_pool46Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0100 : BasePool := (.node gPool6p46_pool46Part0096
    gPool6p46_pool46Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0101 : BasePool := (.leaf ⟨((-127, 680, -8236), (3160,
    7615, 580), (7636, -3140, -377)), 1, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0102 : BasePool := (.leaf ⟨((-1799, -8060, -332), (5668,
    -1505,
    5824), (-5740, 1040, 5855)), 1, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0103 : BasePool := (.node gPool6p46_pool46Part0101
    gPool6p46_pool46Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0104 : BasePool := (.leaf ⟨((4225, 3640, 6100), (6776,
    65,
    -4732), (-2132, 7420, -2951)), 1, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0105 : BasePool := (.leaf ⟨((4039, -3020, -6548), (6452,
    4865,
    1736), (3220, -5960, 4735)), 1, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0106 : BasePool := (.node gPool6p46_pool46Part0104
    gPool6p46_pool46Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0107 : BasePool := (.node gPool6p46_pool46Part0103
    gPool6p46_pool46Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0108 : BasePool := (.node gPool6p46_pool46Part0100
    gPool6p46_pool46Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0109 : BasePool := (.leaf ⟨((-3335, 2668,
    -7076), (-5620, -6049, 368), (-5060, 4960, 4255)), 1, 5, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0110 : BasePool := (.leaf ⟨((6905, -4084,
    1988), (4340, 4865, -5080), (1340, 5288, 6209)), 1, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0111 : BasePool := (.node gPool6p46_pool46Part0109
    gPool6p46_pool46Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0112 : BasePool := (.leaf ⟨((-5825,
    -5156, -2792), (-5860, 4985, 3020), (-200, 4108, -7169)), 1, 6, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0113 : BasePool := (.leaf ⟨((5831, 1508,
    -5660), (-3740, 7105, -1960), (4508, 3944, 5695)), 2, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0114 : BasePool := (.node gPool6p46_pool46Part0112
    gPool6p46_pool46Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0115 : BasePool := (.node gPool6p46_pool46Part0111
    gPool6p46_pool46Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0116 : BasePool := (.leaf ⟨((6391, 88, 5240), (5080,
    -2135,
    -6160), (1288, 7984, -1705)), 2, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0117 : BasePool := (.leaf ⟨((4225,
    6700, 2360), (-6572, 4729, -1660), (-2696, -1028, 7745)), 2, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0118 : BasePool := (.node gPool6p46_pool46Part0116
    gPool6p46_pool46Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0119 : BasePool := (.leaf ⟨((-5447, -1196, -6100), (6196,
    -1697, -5200), (-500, -8000, 2015)), 2, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0120 : BasePool := (.leaf ⟨((-671, -8228, -400), (1340,
    -505, 8140), (-8128, 596, 1375)), 2, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0121 : BasePool := (.node gPool6p46_pool46Part0119
    gPool6p46_pool46Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0122 : BasePool := (.node gPool6p46_pool46Part0118
    gPool6p46_pool46Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0123 : BasePool := (.node gPool6p46_pool46Part0115
    gPool6p46_pool46Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0124 : BasePool := (.node gPool6p46_pool46Part0108
    gPool6p46_pool46Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0125 : BasePool := (.node gPool6p46_pool46Part0093
    gPool6p46_pool46Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0126 : BasePool := (.node gPool6p46_pool46Part0062
    gPool6p46_pool46Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0127 : BasePool := (.leaf ⟨((1567, -944, 8060), (-1856,
    -8033, -580), (7900,
    -1700, -1735)), 2, 1, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0128 : BasePool := (.leaf ⟨((-6583, -2080, -4544),
    (-4640,
    5335, 4280), (1856,
    5960, -5417)), 2, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0129 : BasePool := (.node gPool6p46_pool46Part0127
    gPool6p46_pool46Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0130 : BasePool := (.leaf ⟨((-2617, 6380, -4556), (-7820,
    -2465, 1040),
    (-556, 4640, 6817)), 2, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0131 : BasePool := (.leaf ⟨((-263, 8260, 116), (-1540,
    65,
    -8120), (-8116,
    -280, 1537)), 2, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0132 : BasePool := (.node gPool6p46_pool46Part0130
    gPool6p46_pool46Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0133 : BasePool := (.node gPool6p46_pool46Part0129
    gPool6p46_pool46Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0134 : BasePool := (.leaf ⟨((4535, -3616, -5888), (-4640,
    3625,
    -5800), (5120, 6488, -41)), 2, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0135 : BasePool := (.leaf ⟨((1865, 1616, 7888), (-3760,
    -6985, 2320),
    (7120, -4112, -841)), 2, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0136 : BasePool := (.node gPool6p46_pool46Part0134
    gPool6p46_pool46Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0137 : BasePool := (.leaf ⟨((2015, -6700, -4400), (7820,
    647, 2596),
    (-1760, -4796, 6497)), 2, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0138 : BasePool := (.leaf ⟨((-2785, -7612, -1616), (7780,
    -2759, -412),
    (-160, -1660, 8095)), 2, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0139 : BasePool := (.node gPool6p46_pool46Part0137
    gPool6p46_pool46Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0140 : BasePool := (.node gPool6p46_pool46Part0136
    gPool6p46_pool46Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0141 : BasePool := (.node gPool6p46_pool46Part0133
    gPool6p46_pool46Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0142 : BasePool := (.leaf ⟨((2465, 3536, -7052),
    (-4640, 6625, 1700), (6380, 3452, 3961)), 2, 5, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0143 : BasePool := (.leaf ⟨((-6713, 116, -4820), (3316,
    -5887, -4760), (-3500, -5800, 4735)), 3, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0144 : BasePool := (.node gPool6p46_pool46Part0142
    gPool6p46_pool46Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0145 : BasePool := (.leaf ⟨((-1537, -116, 8120), (116,
    8263, 140), (-8120, 140, -1535)), 3, 1, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0146 : BasePool := (.leaf ⟨((-641, 812, 8200), (5740,
    5945,
    -140), (-5912, 5684, -1025)), 3, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0147 : BasePool := (.node gPool6p46_pool46Part0145
    gPool6p46_pool46Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0148 : BasePool := (.node gPool6p46_pool46Part0144
    gPool6p46_pool46Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0149 : BasePool := (.leaf ⟨((-3871, 7072, 1820),
    (1040, -1505, 8060), (7228, 4004, -185)), 3, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0150 : BasePool := (.leaf ⟨((-5887, -116, -5800),
    (-4916, 4487, 4900), (3080, 6940, -3265)), 3, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0151 : BasePool := (.node gPool6p46_pool46Part0149
    gPool6p46_pool46Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0152 : BasePool := (.leaf ⟨((385, 8216, -812),
    (5240, 385, 6380), (6380, -812, -5191)), 3, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0153 : BasePool := (.leaf ⟨((1345, 5828, 5704), (8060,
    -71,
    -1828), (-1240, 5860, -5695)), 3, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0154 : BasePool := (.node gPool6p46_pool46Part0152
    gPool6p46_pool46Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0155 : BasePool := (.node gPool6p46_pool46Part0151
    gPool6p46_pool46Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0156 : BasePool := (.node gPool6p46_pool46Part0148
    gPool6p46_pool46Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0157 : BasePool := (.node gPool6p46_pool46Part0141
    gPool6p46_pool46Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0158 : BasePool := (.leaf ⟨((5335,
    -6304, 328), (4640, 3625, -5800), (4280, 3928, 5879)), 3, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0159 : BasePool := (.leaf ⟨((-3265, -3080,
    -6940), (-5800, 5887, 116), (4900, 4916, -4487)), 3, 5, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0160 : BasePool := (.node gPool6p46_pool46Part0158
    gPool6p46_pool46Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0161 : BasePool := (.leaf ⟨((3335, 5620,
    5060), (-7540, 2047, 2696), (580, -5704, 5953)), 3, 5, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0162 : BasePool := (.leaf ⟨((2695, 6860, 3740),
    (7052, -3839, 1960), (3364, 2552, -7105)), 4, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0163 : BasePool := (.node gPool6p46_pool46Part0161
    gPool6p46_pool46Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0164 : BasePool := (.node gPool6p46_pool46Part0160
    gPool6p46_pool46Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0165 : BasePool := (.leaf ⟨((-5303,
    -5104, -3760), (496, 4553, -6880), (6320, -4640, -2615)), 4, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0166 : BasePool := (.leaf ⟨((5887, -4084,
    -4120), (5684, 2887, 5260), (-1160, -6580, 4865)), 4, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0167 : BasePool := (.node gPool6p46_pool46Part0165
    gPool6p46_pool46Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0168 : BasePool := (.leaf ⟨((377, 8236,
    580), (-7636, 127, 3160), (3140, -680, 7615)), 4, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0169 : BasePool := (.leaf ⟨((-6689, 848, -4780),
    (-160, 8095, 1660), (4852, 1436, -6535)), 4, 1, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0170 : BasePool := (.node gPool6p46_pool46Part0168
    gPool6p46_pool46Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0171 : BasePool := (.node gPool6p46_pool46Part0167
    gPool6p46_pool46Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0172 : BasePool := (.node gPool6p46_pool46Part0164
    gPool6p46_pool46Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0173 : BasePool := (.leaf ⟨((-6817, -1040, -4556), (4640,
    -2465, -6380), (-556, -7820, 2617)), 4, 2, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0174 : BasePool := (.leaf ⟨((-1505, 1040, 8060), (5824,
    5855, 332), (-5668, 5740, -1799)), 4, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0175 : BasePool := (.node gPool6p46_pool46Part0173
    gPool6p46_pool46Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0176 : BasePool := (.leaf ⟨((1865, -3440, -7280), (1264,
    -7255, 3752), (-7952, -1960, -1111)), 4, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0177 : BasePool := (.leaf ⟨((-6313, -2360, -4784), (4280,
    -6665, -2360), (-3184, -4280, 6313)), 4, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0178 : BasePool := (.node gPool6p46_pool46Part0176
    gPool6p46_pool46Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0179 : BasePool := (.node gPool6p46_pool46Part0175
    gPool6p46_pool46Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0180 : BasePool := (.leaf ⟨((8095, 1616, -412), (-160,
    2785,
    7780), (1660, -7612, 2759)), 4, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0181 : BasePool := (.leaf ⟨((-2335, -6980, 3760), (3940,
    -4423, -5764), (6880, 164, 4577)), 4, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0182 : BasePool := (.node gPool6p46_pool46Part0180
    gPool6p46_pool46Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0183 : BasePool := (.leaf ⟨((4295, -3940, -5860), (140,
    6905, -4540), (7060, 2260, 3655)), 1, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0184 : BasePool := (.leaf ⟨((6535, 4780, -1660), (20,
    2687,
    7816), (5060, -6184, 2113)), 2, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0185 : BasePool := (.node gPool6p46_pool46Part0183
    gPool6p46_pool46Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0186 : BasePool := (.node gPool6p46_pool46Part0182
    gPool6p46_pool46Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0187 : BasePool := (.node gPool6p46_pool46Part0179
    gPool6p46_pool46Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0188 : BasePool := (.node gPool6p46_pool46Part0172
    gPool6p46_pool46Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0189 : BasePool := (.node gPool6p46_pool46Part0157
    gPool6p46_pool46Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0190 : BasePool := (.leaf ⟨((2925, 354, 7722), (-7650,
    -1053, 2946), (1110, -8190,
    -45)), 0, 5, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0191 : BasePool := (.leaf ⟨((8225, -724, 368), (-140,
    2425,
    7900), (-800, -7868, 2401)), 1,
    5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0192 : BasePool := (.node gPool6p46_pool46Part0190
    gPool6p46_pool46Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0193 : BasePool := (.leaf ⟨((-4345, -196, -7028), (-4060,
    6815, 2320), (5740, 4672, -3679)),
    2, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0194 : BasePool := (.leaf ⟨((-4535, -5120, 4640), (5120,
    -6217, -1856), (4640, 1856, 6583)), 2, 5,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0195 : BasePool := (.node gPool6p46_pool46Part0193
    gPool6p46_pool46Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0196 : BasePool := (.node gPool6p46_pool46Part0192
    gPool6p46_pool46Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0197 : BasePool := (.leaf ⟨((-3325, 3154, 6878), (-5890,
    -5795, -190), (4750, -4978,
    4579)), 3, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0198 : BasePool := (.leaf ⟨((-1235, -5054, -6422), (7790,
    1235, -2470), (2470, -6422,
    4579)), 1, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0199 : BasePool := (.node gPool6p46_pool46Part0197
    gPool6p46_pool46Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0200 : BasePool := (.leaf ⟨((-7875, -2454, 522), (-2250,
    6147, -5046), (1110,
    -4950, -6525)), 0, 6, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0201 : BasePool := (.leaf ⟨((-1865, -3440, -7280), (7120,
    2785, -3140), (3760,
    -6980, 2335)), 1, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0202 : BasePool := (.node gPool6p46_pool46Part0200
    gPool6p46_pool46Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0203 : BasePool := (.node gPool6p46_pool46Part0199
    gPool6p46_pool46Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0204 : BasePool := (.node gPool6p46_pool46Part0196
    gPool6p46_pool46Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0205 : BasePool := (.leaf ⟨((-2465, 7060, 3520), (6380,
    -385, 5240), (4640, 4280, -5335)), 1, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0206 : BasePool := (.leaf ⟨((185, 5660, -6020), (4780,
    -4985,
    -4540), (-6740, -3380, -3385)), 2, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0207 : BasePool := (.node gPool6p46_pool46Part0205
    gPool6p46_pool46Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0208 : BasePool := (.leaf ⟨((-2815, 5260, 5720), (-3020,
    4865, -5960), (-7160, -4120, 265)), 3, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0209 : BasePool := (.leaf ⟨((2643, -126, -7830), (7650,
    -1725,
    2610), (-1674, -8082, -435)), 0, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0210 : BasePool := (.node gPool6p46_pool46Part0208
    gPool6p46_pool46Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0211 : BasePool := (.node gPool6p46_pool46Part0207
    gPool6p46_pool46Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0212 : BasePool := (.leaf ⟨((2115, 3870, -6990),
    (-3426, -6093, -4410), (-7218, 4026, 45)), 0, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0213 : BasePool := (.leaf ⟨((435, 3510, -7470), (-7830,
    2541, 738), (2610, 7038, 3459)), 0, 5, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0214 : BasePool := (.node gPool6p46_pool46Part0212
    gPool6p46_pool46Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0215 : BasePool := (.leaf ⟨((2925, -6786, -3702), (-4350,
    1827, -6786), (6390, 4350, -2925)), 0, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0216 : BasePool := (.leaf ⟨((3455, -7160, -2260), (-6440,
    -4105, 3160), (-3860, 440, -7295)), 3, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0217 : BasePool := (.node gPool6p46_pool46Part0215
    gPool6p46_pool46Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0218 : BasePool := (.node gPool6p46_pool46Part0214
    gPool6p46_pool46Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0219 : BasePool := (.node gPool6p46_pool46Part0211
    gPool6p46_pool46Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0220 : BasePool := (.node gPool6p46_pool46Part0204
    gPool6p46_pool46Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0221 : BasePool := (.leaf ⟨((185, 1420, 8140), (8260,
    185,
    -220), (-220, 8140, -1415)), 4, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0222 : BasePool := (.leaf ⟨((-2825,
    1400, 7640), (7400, -1985, 3100), (2360, 7900, -575)), 4, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0223 : BasePool := (.node gPool6p46_pool46Part0221
    gPool6p46_pool46Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0224 : BasePool := (.leaf ⟨((1245,
    5310, 6210), (-7326, 3507, -1530), (-3618, -5274, 5235)), 0, 1, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0225 : BasePool := (.leaf ⟨((4131, 3858,
    6030), (6642, 531, -4890), (-2670, 7290, -2835)), 0, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0226 : BasePool := (.node gPool6p46_pool46Part0224
    gPool6p46_pool46Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0227 : BasePool := (.node gPool6p46_pool46Part0223
    gPool6p46_pool46Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0228 : BasePool := (.leaf ⟨((5613, -90, -6066), (666,
    -8205,
    738), (-6030, -990, -5565)), 0, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0229 : BasePool := (.leaf ⟨((-5619, -4410, 4158), (4410,
    915, 6930), (-4158, 6930, 1731)), 0, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0230 : BasePool := (.node gPool6p46_pool46Part0228
    gPool6p46_pool46Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0231 : BasePool := (.leaf ⟨((-5565, -4410, -4230),
    (-4230,
    6909, -1638), (4410, 1062, -6909)), 0, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0232 : BasePool := (.leaf ⟨((-2925, 3702, 6786), (6390,
    -2925, 4350), (4350, 6786, -1827)), 0, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0233 : BasePool := (.node gPool6p46_pool46Part0231
    gPool6p46_pool46Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0234 : BasePool := (.node gPool6p46_pool46Part0230
    gPool6p46_pool46Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0235 : BasePool := (.node gPool6p46_pool46Part0227
    gPool6p46_pool46Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0236 : BasePool := (.leaf ⟨((-1485, -1914, -7902),
    (-7830,
    -1827, 1914), (-2190, 7830, -1485)), 0,
    5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0237 : BasePool := (.leaf ⟨((5715, 4722, -3654), (-2610,
    6525, 4350), (5370, -1854, 6003)), 0, 5, 20,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0238 : BasePool := (.node gPool6p46_pool46Part0236
    gPool6p46_pool46Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0239 : BasePool := (.leaf ⟨((1111, 1960, -7952), (3752,
    -7255, -1264), (-7280, -3440, -1865)), 1, 2,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0240 : BasePool := (.leaf ⟨((7417, -140, -3644), (-3020,
    -4865, -5960), (-2044, 6680, -4417)), 1, 2, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0241 : BasePool := (.node gPool6p46_pool46Part0239
    gPool6p46_pool46Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0242 : BasePool := (.node gPool6p46_pool46Part0238
    gPool6p46_pool46Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0243 : BasePool := (.leaf ⟨((-841, -7120, 4112), (-7888,
    1865, 1616), (-2320, -3760,
    -6985)), 1, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0244 : BasePool := (.leaf ⟨((1889, -7120, -3748), (7648,
    2785, -1436), (2500, -3140,
    7225)), 1, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0245 : BasePool := (.node gPool6p46_pool46Part0243
    gPool6p46_pool46Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0246 : BasePool := (.leaf ⟨((2297, 6740, 4196), (1460,
    3935,
    -7120), (-7804, 2720,
    -97)), 1, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0247 : BasePool := (.leaf ⟨((3487, -2960, -6884), (4640,
    6815, -580), (5884, -3620, 4537)),
    1, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0248 : BasePool := (.node gPool6p46_pool46Part0246
    gPool6p46_pool46Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0249 : BasePool := (.node gPool6p46_pool46Part0245
    gPool6p46_pool46Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0250 : BasePool := (.node gPool6p46_pool46Part0242
    gPool6p46_pool46Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0251 : BasePool := (.node gPool6p46_pool46Part0235
    gPool6p46_pool46Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0252 : BasePool := (.node gPool6p46_pool46Part0220
    gPool6p46_pool46Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0253 : BasePool := (.node gPool6p46_pool46Part0189
    gPool6p46_pool46Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0254 : BasePool := (.node gPool6p46_pool46Part0126
    gPool6p46_pool46Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0255 : BasePool := (.leaf ⟨((-6943, 3440,
    2876), (1760, -2785, 7580), (4124, 6980, 1607)), 1, 2, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0256 : BasePool := (.leaf ⟨((1537, 5800, -5684),
    (-5960, 4735, 3220), (5516, 3500, 5063)), 1, 2, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0257 : BasePool := (.node gPool6p46_pool46Part0255
    gPool6p46_pool46Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0258 : BasePool := (.leaf ⟨((-4735, -5800,
    3500), (4760, -5887, -3316), (4820, 116, 6713)), 1, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0259 : BasePool := (.leaf ⟨((575, 7076, 4232),
    (-5860, 3335, -4780), (-5800, -2668, 5249)), 1, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0260 : BasePool := (.node gPool6p46_pool46Part0258
    gPool6p46_pool46Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0261 : BasePool := (.node gPool6p46_pool46Part0257
    gPool6p46_pool46Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0262 : BasePool := (.leaf ⟨((-4865,
    -5960, -3020), (6680, -4417, -2044), (-140, -3644, 7417)), 1, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0263 : BasePool := (.leaf ⟨((5695,
    -3944, -4508), (1960, 7105, -3740), (5660, 1508, 5831)), 1, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0264 : BasePool := (.node gPool6p46_pool46Part0262
    gPool6p46_pool46Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0265 : BasePool := (.leaf ⟨((5945,
    812, 5684), (-140, -8159, 1312), (5740, -1040, -5855)), 1, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0266 : BasePool := (.leaf ⟨((-4105, 3944,
    -5992), (6440, -1015, -5080), (-3160, -7192, -2569)), 1, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0267 : BasePool := (.node gPool6p46_pool46Part0265
    gPool6p46_pool46Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0268 : BasePool := (.node gPool6p46_pool46Part0264
    gPool6p46_pool46Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0269 : BasePool := (.node gPool6p46_pool46Part0261
    gPool6p46_pool46Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0270 : BasePool := (.leaf ⟨((2465, -2320, -7540), (-3520,
    -7393, 1124), (-7060, 2876, -3193)), 1, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0271 : BasePool := (.leaf ⟨((1799, -5668, 5740), (-8060,
    -1505, 1040), (332, -5824, -5855)), 2, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0272 : BasePool := (.node gPool6p46_pool46Part0270
    gPool6p46_pool46Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0273 : BasePool := (.leaf ⟨((-1505, -1040, 8060), (-7072,
    -3871, -1820), (4004, -7228, -185)), 2, 1, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0274 : BasePool := (.leaf ⟨((-545, 340, 8240), (7412,
    3641,
    340), (-3616, 7412, -545)), 2, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0275 : BasePool := (.node gPool6p46_pool46Part0273
    gPool6p46_pool46Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0276 : BasePool := (.node gPool6p46_pool46Part0272
    gPool6p46_pool46Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0277 : BasePool := (.leaf ⟨((-1247, 5104, 6380), (8096,
    -97,
    1660), (1100, 6500, -4985)), 2, 1, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0278 : BasePool := (.leaf ⟨((-809, 2488, -7840), (8120,
    -1015, -1160), (-1312, -7816, -2345)), 2, 1, 13,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0279 : BasePool := (.node gPool6p46_pool46Part0277
    gPool6p46_pool46Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0280 : BasePool := (.leaf ⟨((185, 3380, 7540), (-6292,
    -4831, 2320), (5356, -5792, 2465)), 2, 1, 14,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0281 : BasePool := (.leaf ⟨((-1663, -4984, -6380),
    (-3416,
    6337, -4060), (7340, 1820, -3335)), 2, 1, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0282 : BasePool := (.node gPool6p46_pool46Part0280
    gPool6p46_pool46Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0283 : BasePool := (.node gPool6p46_pool46Part0279
    gPool6p46_pool46Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0284 : BasePool := (.node gPool6p46_pool46Part0276
    gPool6p46_pool46Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0285 : BasePool := (.node gPool6p46_pool46Part0269
    gPool6p46_pool46Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0286 : BasePool := (.leaf ⟨((1025, -1000, 8140), (-4808,
    -6719, -220), (6644,
    -4708, -1415)), 2, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0287 : BasePool := (.leaf ⟨((809, 8120, 1312), (2488,
    1015,
    -7816), (-7840, 1160,
    -2345)), 2, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0288 : BasePool := (.node gPool6p46_pool46Part0286
    gPool6p46_pool46Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0289 : BasePool := (.leaf ⟨((-1271, -7160, -3928), (8072,
    -1705, 496), (-1240,
    -3760, 7255)), 2, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0290 : BasePool := (.leaf ⟨((-3935, 3760, -6220), (5440,
    -3167, -5356), (-4820,
    -6644, -967)), 2, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0291 : BasePool := (.node gPool6p46_pool46Part0289
    gPool6p46_pool46Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0292 : BasePool := (.node gPool6p46_pool46Part0288
    gPool6p46_pool46Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0293 : BasePool := (.leaf ⟨((-6815, 3760, 2780), (-4640,
    -6047,
    -3196), (580, -4196, 7097)), 2, 5, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0294 : BasePool := (.leaf ⟨((-1375, -8128, -596), (400,
    -671, 8228),
    (-8140, 1340, 505)), 2, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0295 : BasePool := (.node gPool6p46_pool46Part0293
    gPool6p46_pool46Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0296 : BasePool := (.leaf ⟨((-3745, 6092, 4144), (-7340,
    -2681,
    -2692), (-640, -4900, 6625)), 2, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0297 : BasePool := (.leaf ⟨((4225, -7064, -748), (2360,
    575,
    7900),
    (-6700, -4252, 2311)), 2, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0298 : BasePool := (.node gPool6p46_pool46Part0296
    gPool6p46_pool46Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0299 : BasePool := (.node gPool6p46_pool46Part0295
    gPool6p46_pool46Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0300 : BasePool := (.node gPool6p46_pool46Part0292
    gPool6p46_pool46Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0301 : BasePool := (.leaf ⟨((385, 8248, -364),
    (-4280, 511, 7052), (7060, -140, 4295)), 2, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0302 : BasePool := (.leaf ⟨((575, 2852, -7736), (-3100,
    -7111, -2852), (-7640, 3100, 575)), 2, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0303 : BasePool := (.node gPool6p46_pool46Part0301
    gPool6p46_pool46Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0304 : BasePool := (.leaf ⟨((-3335, -580, 7540),
    (-2948, -7489, -1880), (6964, -3448, 2815)), 3, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0305 : BasePool := (.leaf ⟨((-505, -1340, -8140),
    (8228, -671, -400), (-596, -8128, 1375)), 3, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0306 : BasePool := (.node gPool6p46_pool46Part0304
    gPool6p46_pool46Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0307 : BasePool := (.node gPool6p46_pool46Part0303
    gPool6p46_pool46Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0308 : BasePool := (.leaf ⟨((4729, -5428,
    4060), (-6580, -4865, 1160), (1628, -3896, -7105)), 3, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0309 : BasePool := (.leaf ⟨((-6265, 1180,
    -5260), (-4508, -5569, 4120), (-2956, 5992, 4865)), 3, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0310 : BasePool := (.node gPool6p46_pool46Part0308
    gPool6p46_pool46Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0311 : BasePool := (.leaf ⟨((1079,
    -6128, -5440), (1040, 5545, -6040), (8128, 104, 1495)), 3, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0312 : BasePool := (.leaf ⟨((3335, -5684,
    4988), (1460, -4865, -6520), (7420, 3512, -959)), 3, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0313 : BasePool := (.node gPool6p46_pool46Part0311
    gPool6p46_pool46Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0314 : BasePool := (.node gPool6p46_pool46Part0310
    gPool6p46_pool46Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0315 : BasePool := (.node gPool6p46_pool46Part0307
    gPool6p46_pool46Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0316 : BasePool := (.node gPool6p46_pool46Part0300
    gPool6p46_pool46Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0317 : BasePool := (.node gPool6p46_pool46Part0285
    gPool6p46_pool46Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0318 : BasePool := (.leaf ⟨((-1015, 5800, -5800), (-5080,
    -5033, -4144), (-6440, 3056, 4183)), 3,
    5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0319 : BasePool := (.leaf ⟨((-6265, 1180, -5260), (-4100,
    4193, 5824), (3500, 7024, -2593)), 3, 5,
    14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0320 : BasePool := (.node gPool6p46_pool46Part0318
    gPool6p46_pool46Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0321 : BasePool := (.leaf ⟨((185, -5660, 6020), (8260,
    287,
    16), (-220, 6016, 5663)), 3, 5, 19,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0322 : BasePool := (.leaf ⟨((-6535, -20, 5060), (4780,
    2687,
    6184), (-1660, 7816, -2113)), 3, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0323 : BasePool := (.node gPool6p46_pool46Part0321
    gPool6p46_pool46Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0324 : BasePool := (.node gPool6p46_pool46Part0320
    gPool6p46_pool46Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0325 : BasePool := (.leaf ⟨((4865, -1460, -6520), (1780,
    8057, -476), (6440, -1124, 5057)), 3, 6,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0326 : BasePool := (.leaf ⟨((-1439, 5648, -5860), (6880,
    -2335, -3940), (-4348, -5564, -4295)), 4, 1, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0327 : BasePool := (.node gPool6p46_pool46Part0325
    gPool6p46_pool46Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0328 : BasePool := (.leaf ⟨((2401, 368, -7900), (-800,
    8225,
    140), (7868, 724, 2425)), 4, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0329 : BasePool := (.leaf ⟨((-2311, 4252, 6700), (7900,
    575,
    2360), (748, 7064, -4225)), 4, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0330 : BasePool := (.node gPool6p46_pool46Part0328
    gPool6p46_pool46Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0331 : BasePool := (.node gPool6p46_pool46Part0327
    gPool6p46_pool46Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0332 : BasePool := (.node gPool6p46_pool46Part0324
    gPool6p46_pool46Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0333 : BasePool := (.leaf ⟨((-55, 3760, 7360), (-4432,
    6199,
    -3200), (-6976, -3968, 1975)), 4, 1,
    7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0334 : BasePool := (.leaf ⟨((-673, -1964, -8000), (6964,
    -4423, 500), (-4400, -6700, 2015)), 4, 1, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0335 : BasePool := (.node gPool6p46_pool46Part0333
    gPool6p46_pool46Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0336 : BasePool := (.leaf ⟨((-1, 1432, 8140), (2920,
    -7615,
    1340), (7732, 2876, -505)), 4, 1, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0337 : BasePool := (.leaf ⟨((3487, -5380, 5216), (2020,
    6215, 5060), (-7216, -860, 3937)), 4, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0338 : BasePool := (.node gPool6p46_pool46Part0336
    gPool6p46_pool46Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0339 : BasePool := (.node gPool6p46_pool46Part0335
    gPool6p46_pool46Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0340 : BasePool := (.leaf ⟨((-545, -340, 8240), (1396,
    8135,
    428), (-8128, 1420, -479)), 4, 2, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0341 : BasePool := (.leaf ⟨((5687, 400, -5984), (-2960,
    -6985, -3280), (-5216, 4400, -4663)), 4, 2, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0342 : BasePool := (.node gPool6p46_pool46Part0340
    gPool6p46_pool46Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0343 : BasePool := (.leaf ⟨((-3455, -2488, -7084), (6440,
    -4991, -1388), (-3860, -6100, 4025)), 4,
    5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0344 : BasePool := (.leaf ⟨((-65, -8260, -280), (1540,
    263,
    -8116), (8120, -116, 1537)), 4, 5, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0345 : BasePool := (.node gPool6p46_pool46Part0343
    gPool6p46_pool46Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0346 : BasePool := (.node gPool6p46_pool46Part0342
    gPool6p46_pool46Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0347 : BasePool := (.node gPool6p46_pool46Part0339
    gPool6p46_pool46Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0348 : BasePool := (.node gPool6p46_pool46Part0332
    gPool6p46_pool46Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0349 : BasePool := (.leaf ⟨((-1535, -6580, 4760), (-6580,
    3847, 3196),
    (-4760, -3196, -5953)), 4, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0350 : BasePool := (.leaf ⟨((1025, 4084, -7112), (-140,
    7175, 4100),
    (8200, -388, 959)), 4, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0351 : BasePool := (.node gPool6p46_pool46Part0349
    gPool6p46_pool46Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0352 : BasePool := (.leaf ⟨((185, 7228, -4004), (1820,
    3871,
    7072),
    (8060, -1040, -1505)), 4, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0353 : BasePool := (.leaf ⟨((5795, 4598, 3686), (5510,
    -6061, -1102), (2090,
    3230, -7315)), 1, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0354 : BasePool := (.node gPool6p46_pool46Part0352
    gPool6p46_pool46Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0355 : BasePool := (.node gPool6p46_pool46Part0351
    gPool6p46_pool46Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0356 : BasePool := (.leaf ⟨((-6335, -56, 5308), (-4840,
    3455,
    -5740), (-2180, -7508, -2681)), 1, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0357 : BasePool := (.leaf ⟨((-2785, 6128, -4796), (5120,
    5279,
    3772), (5860, -1700, -5575)), 2, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0358 : BasePool := (.node gPool6p46_pool46Part0356
    gPool6p46_pool46Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0359 : BasePool := (.leaf ⟨((-2717, 494, -7790), (6194,
    -4883, -2470), (-4750, -6650, 1235)), 3, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0360 : BasePool := (.leaf ⟨((3935, 7120, -1460), (-3760,
    3415, 6520), (6220, -2440, 4865)), 4, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0361 : BasePool := (.node gPool6p46_pool46Part0359
    gPool6p46_pool46Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0362 : BasePool := (.node gPool6p46_pool46Part0358
    gPool6p46_pool46Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0363 : BasePool := (.node gPool6p46_pool46Part0355
    gPool6p46_pool46Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0364 : BasePool := (.leaf ⟨((-6051,
    -4950, 2682), (-1530, 5235, 6210), (-5418, 4050, -4749)), 0, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0365 : BasePool := (.leaf ⟨((3357, -4350,
    -6174), (4626, 6525, -2082), (5970, -2610, 5085)), 0, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0366 : BasePool := (.node gPool6p46_pool46Part0364
    gPool6p46_pool46Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0367 : BasePool := (.leaf ⟨((65, -8260,
    -280), (7364, 185, -3748), (3752, -220, 7361)), 1, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0368 : BasePool := (.leaf ⟨((2495, 6440, -4540),
    (-424, 4865, 6668), (7868, -1780, 1799)), 1, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0369 : BasePool := (.node gPool6p46_pool46Part0367
    gPool6p46_pool46Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0370 : BasePool := (.node gPool6p46_pool46Part0366
    gPool6p46_pool46Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0371 : BasePool := (.leaf ⟨((2615, 6224,
    -4768), (3760, 3415, 6520), (6880, -4232, -1751)), 1, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0372 : BasePool := (.leaf ⟨((-6335, -5180,
    1160), (-3140, 5113, 5684), (-4280, 3916, -5887)), 2, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0373 : BasePool := (.node gPool6p46_pool46Part0371
    gPool6p46_pool46Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0374 : BasePool := (.leaf ⟨((-545, 3616,
    7412), (-8240, -545, -340), (340, -7412, 3641)), 2, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0375 : BasePool := (.leaf ⟨((2825, -1400, 7640),
    (6328, 5129, -1400), (-4504, 6328, 2825)), 3, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0376 : BasePool := (.node gPool6p46_pool46Part0374
    gPool6p46_pool46Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0377 : BasePool := (.node gPool6p46_pool46Part0373
    gPool6p46_pool46Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0378 : BasePool := (.node gPool6p46_pool46Part0370
    gPool6p46_pool46Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0379 : BasePool := (.node gPool6p46_pool46Part0363
    gPool6p46_pool46Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0380 : BasePool := (.node gPool6p46_pool46Part0348
    gPool6p46_pool46Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0381 : BasePool := (.node gPool6p46_pool46Part0317
    gPool6p46_pool46Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0382 : BasePool := (.leaf ⟨((2015, -7664, 2348), (-1760,
    -2785, -7580), (7820, 1348, -2311)), 3, 5,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0383 : BasePool := (.leaf ⟨((6535, -2932, -4124), (-20,
    -6751, 4768), (-5060, -3760, -5345)), 3, 6, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0384 : BasePool := (.node gPool6p46_pool46Part0382
    gPool6p46_pool46Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0385 : BasePool := (.leaf ⟨((3199, 6380, -4168), (-7532,
    3335, -676), (1160, 4060, 7105)), 4, 2, 4,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0386 : BasePool := (.leaf ⟨((2785, 3440, 6980), (-6784,
    4705, 388), (-3812, -5860, 4409)), 4, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0387 : BasePool := (.node gPool6p46_pool46Part0385
    gPool6p46_pool46Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0388 : BasePool := (.node gPool6p46_pool46Part0384
    gPool6p46_pool46Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0389 : BasePool := (.leaf ⟨((1015, 200, -8200), (-8120,
    1193, -976), (1160, 8176, 343)), 4, 5, 5,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0390 : BasePool := (.leaf ⟨((5945, -812, -5684), (5740,
    641,
    5912), (-140, -8200, 1025)), 4, 6, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0391 : BasePool := (.node gPool6p46_pool46Part0389
    gPool6p46_pool46Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0392 : BasePool := (.leaf ⟨((2755, -190, 7790), (1102,
    8189,
    -190), (-7714, 1102, 2755)), 4, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0393 : BasePool := (.leaf ⟨((-3935, 4820, -5440), (6740,
    4735, -680), (2720, -4760, -6185)), 4, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0394 : BasePool := (.node gPool6p46_pool46Part0392
    gPool6p46_pool46Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0395 : BasePool := (.node gPool6p46_pool46Part0391
    gPool6p46_pool46Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0396 : BasePool := (.node gPool6p46_pool46Part0388
    gPool6p46_pool46Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0397 : BasePool := (.leaf ⟨((4535, -640, 6880), (-5120,
    5215, 3860), (-4640, -6380, 2465)),
    2, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0398 : BasePool := (.leaf ⟨((3905, -5060, -5240), (1340,
    -5345, 6160), (-7160, -3760, -1705)), 4,
    0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0399 : BasePool := (.node gPool6p46_pool46Part0397
    gPool6p46_pool46Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0400 : BasePool := (.leaf ⟨((-1015, -5080, 6440), (1160,
    6335, 5180), (-8120, 1540, -65)), 1,
    0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0401 : BasePool := (.leaf ⟨((6185, 4480, -3160), (-4640,
    6815, 580), (2920, 1340, 7615)), 3, 0, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0402 : BasePool := (.node gPool6p46_pool46Part0400
    gPool6p46_pool46Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0403 : BasePool := (.node gPool6p46_pool46Part0399
    gPool6p46_pool46Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0404 : BasePool := (.leaf ⟨((7735, 1760, -2320), (2720,
    -2015, 7540), (1040, -7820, -2465)),
    4, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0405 : BasePool := (.leaf ⟨((-3357, -4026, -6390), (7290,
    -3555, -1590), (-1974, -6282, 4995)), 0,
    1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0406 : BasePool := (.node gPool6p46_pool46Part0404
    gPool6p46_pool46Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0407 : BasePool := (.leaf ⟨((621, 4830, -6678), (-1890,
    -6435, -4830), (-8022, 1890, 621)), 0,
    3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0408 : BasePool := (.leaf ⟨((6525, -4350, -2610), (4626,
    3357, 5970), (-2082, -6174, 5085)), 0, 4,
    16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0409 : BasePool := (.node gPool6p46_pool46Part0407
    gPool6p46_pool46Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0410 : BasePool := (.node gPool6p46_pool46Part0406
    gPool6p46_pool46Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0411 : BasePool := (.node gPool6p46_pool46Part0403
    gPool6p46_pool46Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0412 : BasePool := (.node gPool6p46_pool46Part0396
    gPool6p46_pool46Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0413 : BasePool := (.leaf ⟨((1341, -6138, 5370), (5862,
    4509, 3690),
    (-5670, 3210, 5085)), 0, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0414 : BasePool := (.leaf ⟨((3405, 6966, -2862), (-7290,
    3837, 666), (1890,
    2250, 7725)), 0, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0415 : BasePool := (.node gPool6p46_pool46Part0413
    gPool6p46_pool46Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0416 : BasePool := (.leaf ⟨((-5715, 1134, 5862), (-5970,
    -963, -5634), (-90,
    -8130, 1485)), 0, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0417 : BasePool := (.leaf ⟨((7395, 2142, -3006), (2610,
    1725, 7650), (2610, -7794,
    867)), 0, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0418 : BasePool := (.node gPool6p46_pool46Part0416
    gPool6p46_pool46Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0419 : BasePool := (.node gPool6p46_pool46Part0415
    gPool6p46_pool46Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0420 : BasePool := (.leaf ⟨((-435, -4698, -6786), (7290,
    -3405, 1890),
    (-3870, -5886, 4323)), 0, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0421 : BasePool := (.leaf ⟨((7415, 280, -3640), (3640,
    65,
    7420), (280,
    -8260, -65)), 3, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0422 : BasePool := (.node gPool6p46_pool46Part0420
    gPool6p46_pool46Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0423 : BasePool := (.leaf ⟨((3935, -1460, -7120), (6220,
    4865, 2440), (3760,
    -6520, 3415)), 3, 0, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0424 : BasePool := (.leaf ⟨((-2785, -6980, 3440), (-3140,
    -2335, -7280), (7120,
    -3760, -1865)), 3, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0425 : BasePool := (.node gPool6p46_pool46Part0423
    gPool6p46_pool46Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0426 : BasePool := (.node gPool6p46_pool46Part0422
    gPool6p46_pool46Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0427 : BasePool := (.node gPool6p46_pool46Part0419
    gPool6p46_pool46Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0428 : BasePool := (.leaf ⟨((483, 5994, -5670), (-5670,
    -3885, -4590), (-5994, 4158, 3885)), 0, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0429 : BasePool := (.leaf ⟨((-45, 6990, -4410), (5886,
    3123,
    4890), (5802, -3114, -4995)), 0, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0430 : BasePool := (.node gPool6p46_pool46Part0428
    gPool6p46_pool46Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0431 : BasePool := (.leaf ⟨((-6867, -4350, 1494), (-3294,
    6525, 3858), (-3210, 2610, -7155)), 0, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0432 : BasePool := (.leaf ⟨((-3891, -7290, 162), (7290,
    -3885,
    270), (-162, 270, 8259)), 0, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0433 : BasePool := (.node gPool6p46_pool46Part0431
    gPool6p46_pool46Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0434 : BasePool := (.node gPool6p46_pool46Part0430
    gPool6p46_pool46Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0435 : BasePool := (.leaf ⟨((4851, -990, -6618), (6450,
    -1485, 4950), (-1782, -8070, -99)), 0, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0436 : BasePool := (.leaf ⟨((4323, 1890, 6786), (5886,
    3405,
    -4698), (-3870, 7290, 435)), 0, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0437 : BasePool := (.node gPool6p46_pool46Part0435
    gPool6p46_pool46Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0438 : BasePool := (.leaf ⟨((5517, -3006, 5370), (5970,
    4365,
    -3690), (-1494, 6342, 5085)), 0, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0439 : BasePool := (.leaf ⟨((5619, -2142, -5670), (-2142,
    6531,
    -4590), (5670, 4590, 3885)), 0, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0440 : BasePool := (.node gPool6p46_pool46Part0438
    gPool6p46_pool46Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0441 : BasePool := (.node gPool6p46_pool46Part0437
    gPool6p46_pool46Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0442 : BasePool := (.node gPool6p46_pool46Part0434
    gPool6p46_pool46Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0443 : BasePool := (.node gPool6p46_pool46Part0427
    gPool6p46_pool46Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0444 : BasePool := (.node gPool6p46_pool46Part0412
    gPool6p46_pool46Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0445 : BasePool := (.leaf ⟨((-1827, 6786, -4350), (6990,
    3555, 2610), (4014, -3102, -6525)), 0, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0446 : BasePool := (.leaf ⟨((-1485, -2946, -7578),
    (-7470,
    -2547, 2454), (-3210, 7290, -2205)), 0, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0447 : BasePool := (.node gPool6p46_pool46Part0445
    gPool6p46_pool46Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0448 : BasePool := (.leaf ⟨((2205, 7758, -1806), (6510,
    -2835, -4230), (-4590, -294, -6867)), 0, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0449 : BasePool := (.leaf ⟨((1485, -90, 8130), (-7050,
    -4131, 1242), (4050, -7158, -819)), 0, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0450 : BasePool := (.node gPool6p46_pool46Part0448
    gPool6p46_pool46Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0451 : BasePool := (.node gPool6p46_pool46Part0447
    gPool6p46_pool46Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0452 : BasePool := (.leaf ⟨((5235, 5886, -2502), (-270,
    -3027, -7686), (-6390, 4950, -1725)), 0, 5, 19,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0453 : BasePool := (.leaf ⟨((3415, -2960, 6920), (-2320,
    6815, 4060), (-7160, -3620, 1985)), 2, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0454 : BasePool := (.node gPool6p46_pool46Part0452
    gPool6p46_pool46Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0455 : BasePool := (.leaf ⟨((-1415, 220, -8140), (-8140,
    185, 1420), (220, 8260, 185)), 2, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0456 : BasePool := (.leaf ⟨((65, 3640, 7420), (280, 7415,
    -3640), (-8260, 280, -65)), 4, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0457 : BasePool := (.node gPool6p46_pool46Part0455
    gPool6p46_pool46Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0458 : BasePool := (.node gPool6p46_pool46Part0454
    gPool6p46_pool46Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0459 : BasePool := (.node gPool6p46_pool46Part0451
    gPool6p46_pool46Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0460 : BasePool := (.leaf ⟨((-3837, -666, -7290), (2250,
    7725, -1890), (6966, -2862, -3405)), 0, 1,
    8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0461 : BasePool := (.leaf ⟨((-8163, 666, 1110), (-1110,
    45,
    -8190), (-666, -8238, 45)), 0, 1, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0462 : BasePool := (.node gPool6p46_pool46Part0460
    gPool6p46_pool46Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0463 : BasePool := (.leaf ⟨((-7347, -990, 3654), (846,
    -8205, -522), (3690, -90, 7395)), 0, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0464 : BasePool := (.leaf ⟨((-1971, -2190, -7722), (-270,
    7965, -2190), (8022, -270, -1971)), 0, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0465 : BasePool := (.node gPool6p46_pool46Part0463
    gPool6p46_pool46Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0466 : BasePool := (.node gPool6p46_pool46Part0462
    gPool6p46_pool46Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0467 : BasePool := (.leaf ⟨((4323, 6786, -1890), (-3870,
    435, -7290), (-5886, 4698, 3405)), 0, 4,
    5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0468 : BasePool := (.leaf ⟨((2835, 3006, 7158), (-2670,
    7533, -2106), (-7290, -1590, 3555)), 0, 5, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0469 : BasePool := (.node gPool6p46_pool46Part0467
    gPool6p46_pool46Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0470 : BasePool := (.leaf ⟨((-6435, -4830, 1890), (-1890,
    -621, -8022), (4830, -6678, -621)), 0, 6,
    16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0471 : BasePool := (.leaf ⟨((-6861, -3798, 2610), (2502,
    861, 7830), (-3870, 7290, 435)), 0, 1, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0472 : BasePool := (.node gPool6p46_pool46Part0470
    gPool6p46_pool46Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0473 : BasePool := (.node gPool6p46_pool46Part0469
    gPool6p46_pool46Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0474 : BasePool := (.node gPool6p46_pool46Part0466
    gPool6p46_pool46Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0475 : BasePool := (.node gPool6p46_pool46Part0459
    gPool6p46_pool46Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0476 : BasePool := (.leaf ⟨((-531, -3858, -7290), (6642,
    4131, -2670), (4890,
    -6030, 2835)), 0, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0477 : BasePool := (.leaf ⟨((483, 5670, 5994), (5994,
    3885,
    -4158), (-5670, 4590,
    -3885)), 0, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0478 : BasePool := (.node gPool6p46_pool46Part0476
    gPool6p46_pool46Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0479 : BasePool := (.leaf ⟨((8211, 630, -702), (-630,
    -915,
    -8190), (-702, 8190,
    -861)), 0, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0480 : BasePool := (.leaf ⟨((-3, -1890, 8046), (-5454,
    -6045, -1422), (6210, -5310,
    -1245)), 0, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0481 : BasePool := (.node gPool6p46_pool46Part0479
    gPool6p46_pool46Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0482 : BasePool := (.node gPool6p46_pool46Part0478
    gPool6p46_pool46Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0483 : BasePool := (.leaf ⟨((6579, -3690, -3378), (1110,
    -4365, 6930),
    (-4878, -5970, -2979)), 0, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0484 : BasePool := (.leaf ⟨((-435, -7290, 3870), (4698,
    -3405, -5886),
    (6786, 1890, 4323)), 0, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0485 : BasePool := (.node gPool6p46_pool46Part0483
    gPool6p46_pool46Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0486 : BasePool := (.leaf ⟨((2157, -3690, -7074), (-7974,
    -1245,
    -1782), (-270, 7290, -3885)), 0, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0487 : BasePool := (.leaf ⟨((4365, -3270, -6210), (630,
    -7101,
    4182), (-6990, -2682, -3501)), 0, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0488 : BasePool := (.node gPool6p46_pool46Part0486
    gPool6p46_pool46Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0489 : BasePool := (.node gPool6p46_pool46Part0485
    gPool6p46_pool46Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0490 : BasePool := (.node gPool6p46_pool46Part0482
    gPool6p46_pool46Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0491 : BasePool := (.leaf ⟨((5345, 5060,
    -3760), (5732, -1849, 5660), (2624, -6268, -4705)), 1, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0492 : BasePool := (.leaf ⟨((-7415, 280, 3640),
    (2408, 6569, 4400), (-2744, 5008, -5975)), 1, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0493 : BasePool := (.node gPool6p46_pool46Part0491
    gPool6p46_pool46Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0494 : BasePool := (.leaf ⟨((3625, 5800, -4640),
    (5288, -5641, -2920), (-5216, -1688, -6185)), 1, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0495 : BasePool := (.leaf ⟨((-2815, 1880, -7540),
    (-3448, -7489, -580), (-6964, 2948, 3335)), 1, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0496 : BasePool := (.node gPool6p46_pool46Part0494
    gPool6p46_pool46Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0497 : BasePool := (.node gPool6p46_pool46Part0493
    gPool6p46_pool46Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0498 : BasePool := (.leaf ⟨((1081,
    -4292, -6980), (-2780, -6815, 3760), (-7708, 1856, -2335)), 1, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0499 : BasePool := (.leaf ⟨((8105, 1040,
    -1240), (368, -7351, -3760), (-1576, 3632, -7255)), 1, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0500 : BasePool := (.node gPool6p46_pool46Part0498
    gPool6p46_pool46Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0501 : BasePool := (.leaf ⟨((2681,
    -2692, 7340), (4900, 6625, 640), (-6092, 4144, 3745)), 1, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0502 : BasePool := (.leaf ⟨((3839, 7052,
    -1960), (6860, -2695, 3740), (2552, -3364, -7105)), 1, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0503 : BasePool := (.node gPool6p46_pool46Part0501
    gPool6p46_pool46Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0504 : BasePool := (.node gPool6p46_pool46Part0500
    gPool6p46_pool46Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0505 : BasePool := (.node gPool6p46_pool46Part0497
    gPool6p46_pool46Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0506 : BasePool := (.node gPool6p46_pool46Part0490
    gPool6p46_pool46Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0507 : BasePool := (.node gPool6p46_pool46Part0475
    gPool6p46_pool46Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0508 : BasePool := (.node gPool6p46_pool46Part0444
    gPool6p46_pool46Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0509 : BasePool := (.node gPool6p46_pool46Part0381
    gPool6p46_pool46Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p46_pool46Part0510 : BasePool := (.node gPool6p46_pool46Part0254
    gPool6p46_pool46Part0509)

/-- Generated certificate root. -/
noncomputable def pool46 : BasePool := gPool6p46_pool46Part0510

theorem pool46_ok : poolValid 19 29 dirs19 dirs29 pool46 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
