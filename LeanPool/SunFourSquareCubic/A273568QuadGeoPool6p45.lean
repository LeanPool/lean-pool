/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p45 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool45` for the quad geo pool6p45 case. -/
noncomputable abbrev gPool6p45_pool45Part0000 : BasePool := (.leaf ⟨((-6559, -3280, 3812), (2912,
    -7585, -1516), (4100, 140, 7175)), 1, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0001 : BasePool := (.leaf ⟨((-1271, -7160, 3928), (8072,
    -1705,
    -496), (1240, 3760, 7255)), 1, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0002 : BasePool := (.node gPool6p45_pool45Part0000
    gPool6p45_pool45Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0003 : BasePool := (.leaf ⟨((2519, -1000, 7808), (-7192,
    -3625, 1856), (3200, -7360, -1975)), 1, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0004 : BasePool := (.leaf ⟨((-1799, -7868, 1780), (-4540,
    2495, 6440), (-6668, 424, -4865)), 1, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0005 : BasePool := (.node gPool6p45_pool45Part0003
    gPool6p45_pool45Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0006 : BasePool := (.node gPool6p45_pool45Part0002
    gPool6p45_pool45Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0007 : BasePool := (.leaf ⟨((-7225, -2500,
    3140), (-3748, 1889, -7120), (1436, -7648, -2785)), 1, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0008 : BasePool := (.leaf ⟨((-575, 3100,
    -7640), (2852, -7111, -3100), (-7736, -2852, -575)), 1, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0009 : BasePool := (.node gPool6p45_pool45Part0007
    gPool6p45_pool45Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0010 : BasePool := (.leaf ⟨((6815,
    4676, 32), (-4060, 5945, -4060), (-2320, 3332, 7199)), 1, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0011 : BasePool := (.leaf ⟨((2465, 7052,
    -3536), (-6380, 3961, 3452), (4640, 1700, 6625)), 2, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0012 : BasePool := (.node gPool6p45_pool45Part0010
    gPool6p45_pool45Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0013 : BasePool := (.node gPool6p45_pool45Part0009
    gPool6p45_pool45Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0014 : BasePool := (.node gPool6p45_pool45Part0006
    gPool6p45_pool45Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0015 : BasePool := (.leaf ⟨((-5951, -4168, 3940), (-200,
    5825, 5860), (-5732, 4124, -4295)), 3, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0016 : BasePool := (.leaf ⟨((4865, 2440, -6220), (2744,
    -7745, -892), (-6092, -1540, -5369)), 3, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0017 : BasePool := (.node gPool6p45_pool45Part0015
    gPool6p45_pool45Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0018 : BasePool := (.leaf ⟨((-1799, 7868, -1780), (4540,
    2495, 6440), (6668, 424, -4865)), 4, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0019 : BasePool := (.leaf ⟨((7673, -1340, 2764), (2180,
    7615, -2360), (-2164, 2920, 7423)), 4, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0020 : BasePool := (.node gPool6p45_pool45Part0018
    gPool6p45_pool45Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0021 : BasePool := (.node gPool6p45_pool45Part0017
    gPool6p45_pool45Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0022 : BasePool := (.leaf ⟨((-575, 860, -8200), (-1124,
    8135, 932), (8168, 1180, -449)), 4, 3, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0023 : BasePool := (.leaf ⟨((4001, -1568, 7060), (2800,
    7775, 140), (-6668, 2324, 4295)), 4, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0024 : BasePool := (.node gPool6p45_pool45Part0022
    gPool6p45_pool45Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0025 : BasePool := (.leaf ⟨((377, 3364, 7540), (-6364,
    4927,
    -1880), (-5260, -5720, 2815)), 4, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0026 : BasePool := (.leaf ⟨((-2015, 4400, -6700), (8000,
    673, -1964), (-500, -6964, -4423)), 4, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0027 : BasePool := (.node gPool6p45_pool45Part0025
    gPool6p45_pool45Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0028 : BasePool := (.node gPool6p45_pool45Part0024
    gPool6p45_pool45Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0029 : BasePool := (.node gPool6p45_pool45Part0021
    gPool6p45_pool45Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0030 : BasePool := (.node gPool6p45_pool45Part0014
    gPool6p45_pool45Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0031 : BasePool := (.leaf ⟨((3555, -6990, 2610), (-1590,
    2115, 7830), (-7290, -3870,
    -435)), 0, 0, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0032 : BasePool := (.leaf ⟨((7277, 3686, 1330), (-3914,
    6973, 2090), (-190, -2470, 7885)),
    2, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0033 : BasePool := (.node gPool6p45_pool45Part0031
    gPool6p45_pool45Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0034 : BasePool := (.leaf ⟨((-1805, 5890, -5510), (-4978,
    3629, 5510), (6346, 4522, 2755)),
    1, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0035 : BasePool := (.leaf ⟨((505, -1340, 8140), (-4460,
    -6905, -860), (6940, -4340, -1145)), 1, 0,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0036 : BasePool := (.node gPool6p45_pool45Part0034
    gPool6p45_pool45Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0037 : BasePool := (.node gPool6p45_pool45Part0033
    gPool6p45_pool45Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0038 : BasePool := (.leaf ⟨((-8189, 190, -1102), (1102,
    2755, -7714), (190, -7790,
    -2755)), 2, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0039 : BasePool := (.leaf ⟨((-505, 4460, -6940), (-1340,
    -6905, -4340), (-8140, 860,
    1145)), 1, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0040 : BasePool := (.node gPool6p45_pool45Part0038
    gPool6p45_pool45Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0041 : BasePool := (.leaf ⟨((-2135, -6440, 4720), (5080,
    -4865, -4340), (6160,
    1780, 5215)), 1, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0042 : BasePool := (.leaf ⟨((6719, -4708, -1000), (220,
    -1415, 8140), (-4808, -6644,
    -1025)), 1, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0043 : BasePool := (.node gPool6p45_pool45Part0041
    gPool6p45_pool45Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0044 : BasePool := (.node gPool6p45_pool45Part0040
    gPool6p45_pool45Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0045 : BasePool := (.node gPool6p45_pool45Part0037
    gPool6p45_pool45Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0046 : BasePool := (.leaf ⟨((-2311, -1348, 7820), (-7580,
    2785,
    -1760), (-2348, -7664, -2015)), 1, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0047 : BasePool := (.leaf ⟨((-3335, -6380, 4060), (-7532,
    3199,
    -1160), (-676, -4168, -7105)), 1, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0048 : BasePool := (.node gPool6p45_pool45Part0046
    gPool6p45_pool45Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0049 : BasePool := (.leaf ⟨((1375, 400, 8140), (8128,
    -671,
    -1340), (596, 8228, -505)), 1, 1, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0050 : BasePool := (.leaf ⟨((-6913, 4280, 1484), (-1960,
    -385, -8020),
    (-4084, -7060, 1337)), 1, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0051 : BasePool := (.node gPool6p45_pool45Part0049
    gPool6p45_pool45Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0052 : BasePool := (.node gPool6p45_pool45Part0048
    gPool6p45_pool45Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0053 : BasePool := (.leaf ⟨((5695, -5660, 1960), (-4508,
    -5831, -3740), (3944, 1508, -7105)), 1, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0054 : BasePool := (.leaf ⟨((4159, -1688, -6940), (-6040,
    3455, -4460), (3812, 7316, 505)), 2, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0055 : BasePool := (.node gPool6p45_pool45Part0053
    gPool6p45_pool45Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0056 : BasePool := (.leaf ⟨((-377, -8236, -580), (-3364,
    -377, 7540), (-7540, 580, -3335)), 4, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0057 : BasePool := (.leaf ⟨((-3625, 5800, -4640), (-232,
    -5249,
    -6380), (-7424, -2668, 2465)), 4, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0058 : BasePool := (.node gPool6p45_pool45Part0056
    gPool6p45_pool45Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0059 : BasePool := (.node gPool6p45_pool45Part0055
    gPool6p45_pool45Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0060 : BasePool := (.node gPool6p45_pool45Part0052
    gPool6p45_pool45Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0061 : BasePool := (.node gPool6p45_pool45Part0045
    gPool6p45_pool45Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0062 : BasePool := (.node gPool6p45_pool45Part0030
    gPool6p45_pool45Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0063 : BasePool := (.leaf ⟨((265, -4120, 7160), (-8152,
    -1289, -440), (1336, -7048, -4105)), 4, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0064 : BasePool := (.leaf ⟨((-2755, 4522, -6346), (-5510,
    3629, 4978), (5510, 5890, 1805)), 3, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0065 : BasePool := (.node gPool6p45_pool45Part0063
    gPool6p45_pool45Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0066 : BasePool := (.leaf ⟨((6061, -3002, 4750), (5510,
    1805, -5890), (1102, 7486, 3325)), 1, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0067 : BasePool := (.leaf ⟨((-2755, -4522, 6346), (5510,
    3629, 4978), (-5510, 5890, 1805)), 2, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0068 : BasePool := (.node gPool6p45_pool45Part0066
    gPool6p45_pool45Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0069 : BasePool := (.node gPool6p45_pool45Part0065
    gPool6p45_pool45Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0070 : BasePool := (.leaf ⟨((-185, -3380, 7540), (8060,
    -1735, -580), (1820, 7340, 3335)), 1, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0071 : BasePool := (.leaf ⟨((-6265, -3500, -4100), (4100,
    -7175, -140), (-3500, -2140, 7175)), 4, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0072 : BasePool := (.node gPool6p45_pool45Part0070
    gPool6p45_pool45Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0073 : BasePool := (.leaf ⟨((6525, 1110, -4950), (-4698,
    4365, -5214), (1914, 6930, 4077)), 0, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0074 : BasePool := (.leaf ⟨((-1705, 7160, -3760), (-8072,
    -1271, 1240), (496, 3928, 7255)), 1, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0075 : BasePool := (.node gPool6p45_pool45Part0073
    gPool6p45_pool45Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0076 : BasePool := (.node gPool6p45_pool45Part0072
    gPool6p45_pool45Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0077 : BasePool := (.node gPool6p45_pool45Part0069
    gPool6p45_pool45Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0078 : BasePool := (.leaf ⟨((-5855, 332, 5824), (5740,
    1799,
    5668), (-1040, 8060, -1505)),
    3, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0079 : BasePool := (.leaf ⟨((1337, 4084, 7060), (-1484,
    -6913, 4280), (8020, -1960, -385)), 4, 4,
    18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0080 : BasePool := (.node gPool6p45_pool45Part0078
    gPool6p45_pool45Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0081 : BasePool := (.leaf ⟨((-265, 4120, -7160), (1000,
    7127, 4064), (8200, -736, -727)), 4, 6,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0082 : BasePool := (.leaf ⟨((8105, 1240, 1040), (-88,
    5641,
    -6040), (-1616, 5912, 5545)), 3, 1, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0083 : BasePool := (.node gPool6p45_pool45Part0081
    gPool6p45_pool45Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0084 : BasePool := (.node gPool6p45_pool45Part0080
    gPool6p45_pool45Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0085 : BasePool := (.leaf ⟨((1015, 200, 8200), (-8120,
    1193,
    976), (-1160, -8176, 343)), 3,
    6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0086 : BasePool := (.leaf ⟨((6905, -1796, -4172), (4540,
    2495, 6440), (-140, -7672, 3071)), 4, 6, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0087 : BasePool := (.node gPool6p45_pool45Part0085
    gPool6p45_pool45Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0088 : BasePool := (.leaf ⟨((-4553, -4640, -5104), (4640,
    2465, -6380), (5104, -6380, 1247)), 2, 2,
    3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0089 : BasePool := (.leaf ⟨((1015, -1160, 8120), (-3944,
    7105, 1508), (-7192, -4060, 319)), 2, 2, 13,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0090 : BasePool := (.node gPool6p45_pool45Part0088
    gPool6p45_pool45Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0091 : BasePool := (.node gPool6p45_pool45Part0087
    gPool6p45_pool45Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0092 : BasePool := (.node gPool6p45_pool45Part0084
    gPool6p45_pool45Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0093 : BasePool := (.node gPool6p45_pool45Part0077
    gPool6p45_pool45Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0094 : BasePool := (.leaf ⟨((3335, 4060, 6380), (-6380,
    -2233, 4756), (4060,
    -6844, 2233)), 3, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0095 : BasePool := (.leaf ⟨((8033, 580, -1856), (580,
    6815,
    4640), (1856, -4640,
    6583)), 4, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0096 : BasePool := (.node gPool6p45_pool45Part0094
    gPool6p45_pool45Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0097 : BasePool := (.leaf ⟨((6061, -1102, -5510), (3230,
    7315, 2090), (4598, -3686,
    5795)), 3, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0098 : BasePool := (.leaf ⟨((1805, 1406, 7942), (7790,
    1805,
    -2090), (-2090, 7942, -931)),
    2, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0099 : BasePool := (.node gPool6p45_pool45Part0097
    gPool6p45_pool45Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0100 : BasePool := (.node gPool6p45_pool45Part0096
    gPool6p45_pool45Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0101 : BasePool := (.leaf ⟨((-3325, -4750, 5890), (1102,
    6061, 5510), (-7486, 3002,
    -1805)), 2, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0102 : BasePool := (.leaf ⟨((-4579, -4750, 4978), (-6878,
    3325, -3154), (-190, -5890,
    -5795)), 2, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0103 : BasePool := (.node gPool6p45_pool45Part0101
    gPool6p45_pool45Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0104 : BasePool := (.leaf ⟨((-2755, 190, -7790), (-7714,
    -1235, 2698), (-1102,
    8170, 589)), 4, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0105 : BasePool := (.leaf ⟨((435, -2610, 7830), (7290,
    -3555, -1590), (3870, 6990,
    2115)), 0, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0106 : BasePool := (.node gPool6p45_pool45Part0104
    gPool6p45_pool45Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0107 : BasePool := (.node gPool6p45_pool45Part0103
    gPool6p45_pool45Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0108 : BasePool := (.node gPool6p45_pool45Part0100
    gPool6p45_pool45Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0109 : BasePool := (.leaf ⟨((-3625, -5800, -4640),
    (-1000,
    -4735,
    6700), (-7360, 3500, 1375)), 2, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0110 : BasePool := (.leaf ⟨((7865, 20, -2540), (-1540,
    -6535, -4820),
    (-2020, 5060, -6215)), 2, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0111 : BasePool := (.node gPool6p45_pool45Part0109
    gPool6p45_pool45Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0112 : BasePool := (.leaf ⟨((-3935, 5440, 4820), (-2720,
    -6185,
    4760), (6740, 680, 4735)), 2, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0113 : BasePool := (.leaf ⟨((6985, 2320, -3760), (3760,
    -6815, 2780),
    (-2320, -4060, -6815)), 2, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0114 : BasePool := (.node gPool6p45_pool45Part0112
    gPool6p45_pool45Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0115 : BasePool := (.node gPool6p45_pool45Part0111
    gPool6p45_pool45Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0116 : BasePool := (.leaf ⟨((6665, -2360, -4280), (-680,
    -7615, 3140), (-4840, -2180, -6335)), 4, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0117 : BasePool := (.leaf ⟨((-3455, 6440, 3860), (-7160,
    -4105, 440), (2260, -3160, 7295)), 4, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0118 : BasePool := (.node gPool6p45_pool45Part0116
    gPool6p45_pool45Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0119 : BasePool := (.leaf ⟨((2345, 3640, -7040), (-1160,
    -7105, -4060), (-7840, 2140, -1505)), 4, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0120 : BasePool := (.leaf ⟨((-6905, 860, 4460), (4340,
    -1145,
    6940), (1340, 8140, 505)), 4, 0, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0121 : BasePool := (.node gPool6p45_pool45Part0119
    gPool6p45_pool45Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0122 : BasePool := (.node gPool6p45_pool45Part0118
    gPool6p45_pool45Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0123 : BasePool := (.node gPool6p45_pool45Part0115
    gPool6p45_pool45Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0124 : BasePool := (.node gPool6p45_pool45Part0108
    gPool6p45_pool45Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0125 : BasePool := (.node gPool6p45_pool45Part0093
    gPool6p45_pool45Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0126 : BasePool := (.node gPool6p45_pool45Part0062
    gPool6p45_pool45Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0127 : BasePool := (.leaf ⟨((-1735, 580, -8060), (-7340,
    3335, 1820), (3380, 7540, -185)), 4, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0128 : BasePool := (.leaf ⟨((3935, -1460, 7120), (6220,
    4865, -2440), (-3760, 6520, 3415)), 4, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0129 : BasePool := (.node gPool6p45_pool45Part0127
    gPool6p45_pool45Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0130 : BasePool := (.leaf ⟨((-7155, -162, 4134), (2190,
    -7155, 3510), (3510, 4134, 6237)), 0, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0131 : BasePool := (.leaf ⟨((6525,
    1914, -4698), (-1350, -6723, -4614), (-4890, 4410, -4995)), 0, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0132 : BasePool := (.node gPool6p45_pool45Part0130
    gPool6p45_pool45Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0133 : BasePool := (.node gPool6p45_pool45Part0129
    gPool6p45_pool45Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0134 : BasePool := (.leaf ⟨((-4995, -4698, 4614), (-4890,
    6525, 1350), (-4410, -1914, -6723)), 0, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0135 : BasePool := (.leaf ⟨((-55, -3760, -7360), (-8240,
    -545, 340), (-640, 7340, -3745)), 1, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0136 : BasePool := (.node gPool6p45_pool45Part0134
    gPool6p45_pool45Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0137 : BasePool := (.leaf ⟨((65, -7420, -3640), (8260,
    -65,
    280), (-280, -3640, 7415)), 1, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0138 : BasePool := (.leaf ⟨((-6185, -680, 5440), (4760,
    -4735, 4820), (2720, 6740, 3935)), 1, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0139 : BasePool := (.node gPool6p45_pool45Part0137
    gPool6p45_pool45Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0140 : BasePool := (.node gPool6p45_pool45Part0136
    gPool6p45_pool45Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0141 : BasePool := (.node gPool6p45_pool45Part0133
    gPool6p45_pool45Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0142 : BasePool := (.leaf ⟨((-7735, 1040, 2720), (2320,
    -2465, 7540), (1760, 7820, 2015)), 1, 0,
    17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0143 : BasePool := (.leaf ⟨((4865, -1780, -6440), (4340,
    -5215, 4720), (-5080, -6160, -2135)), 2, 0, 5,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0144 : BasePool := (.node gPool6p45_pool45Part0142
    gPool6p45_pool45Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0145 : BasePool := (.leaf ⟨((4735, 3220, 5960), (2540,
    -7585, 2080), (6280, 640, -5335)), 2, 0, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0146 : BasePool := (.leaf ⟨((6815, -4640, -580), (4480,
    6185, 3160), (-1340, -2920, 7615)), 3, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0147 : BasePool := (.node gPool6p45_pool45Part0145
    gPool6p45_pool45Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0148 : BasePool := (.node gPool6p45_pool45Part0144
    gPool6p45_pool45Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0149 : BasePool := (.leaf ⟨((-385, -3080, -7660), (-1960,
    -7415, 3080), (-8020, 1960, -385)), 3, 0,
    14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0150 : BasePool := (.leaf ⟨((-2335, 7840, 1180), (-6880,
    -2615, 3760), (3940, 80, 7265)), 4, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0151 : BasePool := (.node gPool6p45_pool45Part0149
    gPool6p45_pool45Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0152 : BasePool := (.leaf ⟨((-3265, -440, -7580), (-3080,
    -7465, 1760), (-6940, 3520, 2785)), 4, 0, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0153 : BasePool := (.leaf ⟨((6215, -4820, -2540), (-5060,
    -6535, 20), (-2020, 1540, -7865)), 4, 0, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0154 : BasePool := (.node gPool6p45_pool45Part0152
    gPool6p45_pool45Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0155 : BasePool := (.node gPool6p45_pool45Part0151
    gPool6p45_pool45Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0156 : BasePool := (.node gPool6p45_pool45Part0148
    gPool6p45_pool45Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0157 : BasePool := (.node gPool6p45_pool45Part0141
    gPool6p45_pool45Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0158 : BasePool := (.leaf ⟨((3069, -4158, 6450), (-1758,
    6381, 4950),
    (-7470, -3210, 1485)), 0, 1, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0159 : BasePool := (.leaf ⟨((-2211, 5202, 6030), (7902,
    2211, 990), (-990,
    6030, -5565)), 0, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0160 : BasePool := (.node gPool6p45_pool45Part0158
    gPool6p45_pool45Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0161 : BasePool := (.leaf ⟨((-3123, 5886, 4890), (6990,
    45,
    4410), (3114,
    5802, -4995)), 0, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0162 : BasePool := (.leaf ⟨((3501, -2682, 6990), (4182,
    7101, 630), (-6210, 3270,
    4365)), 0, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0163 : BasePool := (.node gPool6p45_pool45Part0161
    gPool6p45_pool45Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0164 : BasePool := (.node gPool6p45_pool45Part0160
    gPool6p45_pool45Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0165 : BasePool := (.leaf ⟨((3123, -7650, -186), (7314,
    2925, 2502),
    (-2250, -1110, 7875)), 0, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0166 : BasePool := (.leaf ⟨((3507, -5310, -5274), (-7326,
    -1245, -3618),
    (1530, 6210, -5235)), 0, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0167 : BasePool := (.node gPool6p45_pool45Part0165
    gPool6p45_pool45Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0168 : BasePool := (.leaf ⟨((-3507, 1530, -7326), (-5274,
    5235,
    3618), (5310, 6210, -1245)), 0, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0169 : BasePool := (.leaf ⟨((-1245, -3690, 7290), (522,
    -7395, -3654),
    (8154, -90, 1347)), 0, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0170 : BasePool := (.node gPool6p45_pool45Part0168
    gPool6p45_pool45Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0171 : BasePool := (.node gPool6p45_pool45Part0167
    gPool6p45_pool45Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0172 : BasePool := (.node gPool6p45_pool45Part0164
    gPool6p45_pool45Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0173 : BasePool := (.leaf ⟨((-435, -3510, 7470),
    (-4698, -6045, -3114), (6786, -4410, -1677)), 0, 2, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0174 : BasePool := (.leaf ⟨((-1683, -6510, 4806),
    (594, -4995, -6558), (8070, -990, 1485)), 0, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0175 : BasePool := (.node gPool6p45_pool45Part0173
    gPool6p45_pool45Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0176 : BasePool := (.leaf ⟨((1341, 5370, 6138),
    (-5670, 5085, -3210), (-5862, -3690, 4509)), 0, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0177 : BasePool := (.leaf ⟨((-3507, -4230, 6174),
    (-2826, -5565, -5418), (6930, -4410, 915)), 0, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0178 : BasePool := (.node gPool6p45_pool45Part0176
    gPool6p45_pool45Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0179 : BasePool := (.node gPool6p45_pool45Part0175
    gPool6p45_pool45Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0180 : BasePool := (.leaf ⟨((-2115,
    7218, 3426), (-6990, 45, -4410), (-3870, -4026, 6093)), 0, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0181 : BasePool := (.leaf ⟨((-5085, 6510,
    270), (2610, 2349, -7482), (-5970, -4518, -3501)), 0, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0182 : BasePool := (.node gPool6p45_pool45Part0180
    gPool6p45_pool45Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0183 : BasePool := (.leaf ⟨((2205, 3906,
    6942), (-6510, -3267, 3906), (4590, -6510, 2205)), 0, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0184 : BasePool := (.leaf ⟨((3455, 3860, 6440),
    (2260, -7295, 3160), (7160, 440, -4105)), 1, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0185 : BasePool := (.node gPool6p45_pool45Part0183
    gPool6p45_pool45Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0186 : BasePool := (.node gPool6p45_pool45Part0182
    gPool6p45_pool45Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0187 : BasePool := (.node gPool6p45_pool45Part0179
    gPool6p45_pool45Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0188 : BasePool := (.node gPool6p45_pool45Part0172
    gPool6p45_pool45Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0189 : BasePool := (.node gPool6p45_pool45Part0157
    gPool6p45_pool45Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0190 : BasePool := (.leaf ⟨((-1735, 7340, 3380), (580,
    -3335, 7540), (8060, 1820, 185)), 1, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0191 : BasePool := (.leaf ⟨((-2135, -7760, -1880), (2320,
    -2465, 7540), (-7640, 1420, 2815)), 1, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0192 : BasePool := (.node gPool6p45_pool45Part0190
    gPool6p45_pool45Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0193 : BasePool := (.leaf ⟨((-4865, -140, -6680), (-6580,
    1535, 4760), (1160, 8120, -1015)), 1, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0194 : BasePool := (.leaf ⟨((-7745, 2360, 1660), (2440,
    7895, 160), (-1540, 640, -8095)), 3, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0195 : BasePool := (.node gPool6p45_pool45Part0193
    gPool6p45_pool45Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0196 : BasePool := (.node gPool6p45_pool45Part0192
    gPool6p45_pool45Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0197 : BasePool := (.leaf ⟨((265, 7160, 4120), (-5720,
    -2815, 5260), (5960, -3020, 4865)), 3, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0198 : BasePool := (.leaf ⟨((7265, -3200, -2300), (3200,
    1975, 7360), (-2300, -7360, 2975)), 4, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0199 : BasePool := (.node gPool6p45_pool45Part0197
    gPool6p45_pool45Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0200 : BasePool := (.leaf ⟨((-7395, -2610, 2610), (-2286,
    7827, 1350), (-2898, 486, -7725)), 0, 1, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0201 : BasePool := (.leaf ⟨((-6003, 5046, 2610), (5670,
    5085, 3210), (354, 4122, -7155)), 0, 1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0202 : BasePool := (.node gPool6p45_pool45Part0200
    gPool6p45_pool45Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0203 : BasePool := (.node gPool6p45_pool45Part0199
    gPool6p45_pool45Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0204 : BasePool := (.node gPool6p45_pool45Part0196
    gPool6p45_pool45Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0205 : BasePool := (.leaf ⟨((-1053, 2946, -7650), (-8190,
    -45, 1110), (354, 7722, 2925)), 0,
    1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0206 : BasePool := (.leaf ⟨((2349, -2610, 7482), (-6510,
    -5085, 270), (4518, -5970, -3501)), 0, 2, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0207 : BasePool := (.node gPool6p45_pool45Part0205
    gPool6p45_pool45Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0208 : BasePool := (.leaf ⟨((-99, -3510, -7482), (-5370,
    5715, -2610), (6282, 4830, -2349)), 0, 2,
    4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0209 : BasePool := (.leaf ⟨((-4995, -1590, 6390), (6282,
    -3555, 4026), (1974, 7290, 3357)), 0, 2, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0210 : BasePool := (.node gPool6p45_pool45Part0208
    gPool6p45_pool45Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0211 : BasePool := (.node gPool6p45_pool45Part0207
    gPool6p45_pool45Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0212 : BasePool := (.leaf ⟨((-4221, -5310, 4722), (6990,
    -2115, 3870), (-1278, 5970, 5571)),
    0, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0213 : BasePool := (.leaf ⟨((6045, -5634, -162), (-5310,
    -5613, -2934), (1890, 2250, -7725)), 0, 5,
    9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0214 : BasePool := (.node gPool6p45_pool45Part0212
    gPool6p45_pool45Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0215 : BasePool := (.leaf ⟨((2115, 1098, 7914), (1590,
    7965,
    -1530), (-7830, 1914, 1827)), 0, 5,
    17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0216 : BasePool := (.leaf ⟨((2925, 2502, 7314), (1110,
    -7875, 2250), (7650, 186, -3123)), 0, 6, 5,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0217 : BasePool := (.node gPool6p45_pool45Part0215
    gPool6p45_pool45Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0218 : BasePool := (.node gPool6p45_pool45Part0214
    gPool6p45_pool45Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0219 : BasePool := (.node gPool6p45_pool45Part0211
    gPool6p45_pool45Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0220 : BasePool := (.node gPool6p45_pool45Part0204
    gPool6p45_pool45Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0221 : BasePool := (.leaf ⟨((-1725, 7686, 2502), (-4950,
    -3027, 5886),
    (6390, -270, 5235)), 0, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0222 : BasePool := (.leaf ⟨((1145, -860, -8140), (4340,
    -6905, 1340), (-6940,
    -4460, -505)), 3, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0223 : BasePool := (.node gPool6p45_pool45Part0221
    gPool6p45_pool45Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0224 : BasePool := (.leaf ⟨((1827, 6786, 4350), (-6990,
    3555, -2610),
    (-4014, -3102, 6525)), 0, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0225 : BasePool := (.leaf ⟨((2349, -1218, -7830), (-3618,
    7101, -2190),
    (7050, 4050, 1485)), 0, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0226 : BasePool := (.node gPool6p45_pool45Part0224
    gPool6p45_pool45Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0227 : BasePool := (.node gPool6p45_pool45Part0223
    gPool6p45_pool45Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0228 : BasePool := (.leaf ⟨((-4563, 6066, 3270), (-2190,
    -4995, 6210), (6534, 2562, 4365)), 0, 1, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0229 : BasePool := (.leaf ⟨((-867, -7650, -3006), (-7794,
    1725,
    -2142), (2610, 2610, -7395)), 0, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0230 : BasePool := (.node gPool6p45_pool45Part0228
    gPool6p45_pool45Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0231 : BasePool := (.leaf ⟨((5517, -5970, -1494), (3006,
    4365, -6342), (5370, 3690, 5085)), 0, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0232 : BasePool := (.leaf ⟨((-435, 2610, -7830), (8082,
    1725,
    126), (1674, -7650, -2643)), 0, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0233 : BasePool := (.node gPool6p45_pool45Part0231
    gPool6p45_pool45Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0234 : BasePool := (.node gPool6p45_pool45Part0230
    gPool6p45_pool45Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0235 : BasePool := (.node gPool6p45_pool45Part0227
    gPool6p45_pool45Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0236 : BasePool := (.leaf ⟨((-1347, 7290,
    3654), (-8154, -1245, -522), (90, -3690, 7395)), 0, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0237 : BasePool := (.leaf ⟨((333, -2730, 7794),
    (-5706, -5715, -1758), (5970, -5310, -2115)), 0, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0238 : BasePool := (.node gPool6p45_pool45Part0236
    gPool6p45_pool45Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0239 : BasePool := (.leaf ⟨((-4995, -1974,
    -6282), (6390, -3357, -4026), (-1590, -7290, 3555)), 0, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0240 : BasePool := (.leaf ⟨((-6435, -2730,
    4410), (4410, 819, 6942), (-2730, 7758, 819)), 0, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0241 : BasePool := (.node gPool6p45_pool45Part0239
    gPool6p45_pool45Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0242 : BasePool := (.node gPool6p45_pool45Part0238
    gPool6p45_pool45Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0243 : BasePool := (.leaf ⟨((-2519,
    2080, -7592), (5408, -5335, -3256), (-5720, -5960, 265)), 1, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0244 : BasePool := (.leaf ⟨((511, -140,
    8248), (-7052, -4295, 364), (4280, -7060, -385)), 1, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0245 : BasePool := (.node gPool6p45_pool45Part0243
    gPool6p45_pool45Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0246 : BasePool := (.leaf ⟨((-575, 5860,
    5800), (6044, -3655, 4292), (5608, 4540, -4031)), 1, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0247 : BasePool := (.leaf ⟨((-3497, 2920, -6896),
    (5480, 6185, -160), (5104, -4640, -4553)), 1, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0248 : BasePool := (.node gPool6p45_pool45Part0246
    gPool6p45_pool45Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0249 : BasePool := (.node gPool6p45_pool45Part0245
    gPool6p45_pool45Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0250 : BasePool := (.node gPool6p45_pool45Part0242
    gPool6p45_pool45Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0251 : BasePool := (.node gPool6p45_pool45Part0235
    gPool6p45_pool45Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0252 : BasePool := (.node gPool6p45_pool45Part0220
    gPool6p45_pool45Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0253 : BasePool := (.node gPool6p45_pool45Part0189
    gPool6p45_pool45Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0254 : BasePool := (.node gPool6p45_pool45Part0126
    gPool6p45_pool45Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0255 : BasePool := (.leaf ⟨((4985, -1660, 6380), (-2876,
    -7745, 232), (5932, -2360, -5249)),
    1, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0256 : BasePool := (.leaf ⟨((-4511, -4400, -5348),
    (-6752,
    1375, 4564), (-1540, 6860, -4345)), 1, 2,
    7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0257 : BasePool := (.node gPool6p45_pool45Part0255
    gPool6p45_pool45Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0258 : BasePool := (.leaf ⟨((4025, 3860, -6100), (3316,
    5215, 5488), (6412, -5120, 991)), 1, 2, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0259 : BasePool := (.leaf ⟨((-3745, -340, -7360), (-4916,
    6265, 2212), (5488, 5380, -3041)), 1, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0260 : BasePool := (.node gPool6p45_pool45Part0258
    gPool6p45_pool45Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0261 : BasePool := (.node gPool6p45_pool45Part0257
    gPool6p45_pool45Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0262 : BasePool := (.leaf ⟨((-1697, -3020, 7504), (4820,
    -6535, -1540), (6496, 4060, 3103)), 1, 2,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0263 : BasePool := (.leaf ⟨((-2465, -3860, 6880), (116,
    -7225, -4012), (7888, -1100, 2209)), 1, 2, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0264 : BasePool := (.node gPool6p45_pool45Part0262
    gPool6p45_pool45Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0265 : BasePool := (.leaf ⟨((4537, 580, -6884), (3620,
    6815,
    2960), (5884, -4640, 3487)), 1, 2, 20,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0266 : BasePool := (.leaf ⟨((-7865, 1540, 2020), (-2020,
    -7777, -1936), (1540, -2336, 7777)), 1, 5, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0267 : BasePool := (.node gPool6p45_pool45Part0265
    gPool6p45_pool45Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0268 : BasePool := (.node gPool6p45_pool45Part0264
    gPool6p45_pool45Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0269 : BasePool := (.node gPool6p45_pool45Part0261
    gPool6p45_pool45Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0270 : BasePool := (.leaf ⟨((-1375, 308, 8144), (3500,
    7481,
    308), (-7360, 3500,
    -1375)), 1, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0271 : BasePool := (.leaf ⟨((4735, -3500, 5800), (3220,
    -5063, -5684), (5960, 5516,
    -1537)), 1, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0272 : BasePool := (.node gPool6p45_pool45Part0270
    gPool6p45_pool45Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0273 : BasePool := (.leaf ⟨((-4735, -1000, -6700), (6280,
    -3713, -3884), (-2540,
    -7316, 2887)), 1, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0274 : BasePool := (.leaf ⟨((3935, 1460, -7120), (6740,
    2297, 4196), (2720, -7804,
    -97)), 1, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0275 : BasePool := (.node gPool6p45_pool45Part0273
    gPool6p45_pool45Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0276 : BasePool := (.node gPool6p45_pool45Part0272
    gPool6p45_pool45Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0277 : BasePool := (.leaf ⟨((1705, -1784, 7888), (7160,
    -3415, -2320),
    (3760, 7312, 841)), 1, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0278 : BasePool := (.leaf ⟨((-6335, 5080, 1540), (-4840,
    -4543, -4924), (-2180,
    -4676, 6457)), 1, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0279 : BasePool := (.node gPool6p45_pool45Part0277
    gPool6p45_pool45Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0280 : BasePool := (.leaf ⟨((3625, -1856, 7192), (7360,
    1975, -3200),
    (-1000, 7808, 2519)), 1, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0281 : BasePool := (.leaf ⟨((-4865, 2440, 6220), (-5080,
    3647, -5404),
    (-4340, -7004, -647)), 1, 5, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0282 : BasePool := (.node gPool6p45_pool45Part0280
    gPool6p45_pool45Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0283 : BasePool := (.node gPool6p45_pool45Part0279
    gPool6p45_pool45Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0284 : BasePool := (.node gPool6p45_pool45Part0276
    gPool6p45_pool45Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0285 : BasePool := (.node gPool6p45_pool45Part0269
    gPool6p45_pool45Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0286 : BasePool := (.leaf ⟨((-4345, 6692,
    2156), (-4060, -319, -7192), (-5740, -4840, 3455)), 1, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0287 : BasePool := (.leaf ⟨((-3335, 7540,
    580), (4780, 2593, -6224), (-5860, -2176, -5407)), 1, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0288 : BasePool := (.node gPool6p45_pool45Part0286
    gPool6p45_pool45Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0289 : BasePool := (.leaf ⟨((-4535, 640,
    6880), (640, 8233, -344), (-6880, 344, -4567)), 1, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0290 : BasePool := (.leaf ⟨((1985, -7780, -1960),
    (-7900, -1543, -1876), (1400, 2324, -7807)), 1, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0291 : BasePool := (.node gPool6p45_pool45Part0289
    gPool6p45_pool45Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0292 : BasePool := (.node gPool6p45_pool45Part0288
    gPool6p45_pool45Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0293 : BasePool := (.leaf ⟨((2465,
    -1420, 7760), (-6380, 4423, 2836), (-4640, -6836, 223)), 1, 6, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0294 : BasePool := (.leaf ⟨((-7735, 2912,
    -16), (2720, 7241, 2912), (1040, 2720, -7735)), 1, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0295 : BasePool := (.node gPool6p45_pool45Part0293
    gPool6p45_pool45Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0296 : BasePool := (.leaf ⟨((-6985, -400,
    4400), (-2320, 7337, -3016), (-3760, -3784, -6313)), 1, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0297 : BasePool := (.leaf ⟨((-3265, -4900,
    -5800), (4900, 3463, -5684), (5800, -5684, 1537)), 1, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0298 : BasePool := (.node gPool6p45_pool45Part0296
    gPool6p45_pool45Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0299 : BasePool := (.node gPool6p45_pool45Part0295
    gPool6p45_pool45Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0300 : BasePool := (.node gPool6p45_pool45Part0292
    gPool6p45_pool45Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0301 : BasePool := (.leaf ⟨((-4927, -1336, -6500), (3464,
    -7423, -1100), (-5660, -3380, 4985)), 2, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0302 : BasePool := (.leaf ⟨((377, -3364, 7540), (6364,
    4927,
    1880), (-5260, 5720, 2815)), 2, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0303 : BasePool := (.node gPool6p45_pool45Part0301
    gPool6p45_pool45Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0304 : BasePool := (.leaf ⟨((-2785, 5120, 5860), (-6128,
    -5279, 1700), (4796, -3772, 5575)), 2, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0305 : BasePool := (.leaf ⟨((-3385, 20, 7540), (-5132,
    6049,
    -2320), (-5524, -5632, -2465)), 2, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0306 : BasePool := (.node gPool6p45_pool45Part0304
    gPool6p45_pool45Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0307 : BasePool := (.node gPool6p45_pool45Part0303
    gPool6p45_pool45Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0308 : BasePool := (.leaf ⟨((71, -7972, -2180), (-7900,
    575,
    -2360), (2428, 2104, -7615)), 2, 1, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0309 : BasePool := (.leaf ⟨((7073, -2836, -3200), (2036,
    7673, -2300), (3760, 1180, 7265)), 2, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0310 : BasePool := (.node gPool6p45_pool45Part0308
    gPool6p45_pool45Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0311 : BasePool := (.leaf ⟨((-4031, 7192, -580), (1240,
    1345, 8060), (7108, 3844, -1735)), 2, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0312 : BasePool := (.leaf ⟨((1889, -3748, 7120), (-2500,
    -7225, -3140), (7648, -1436, -2785)), 2, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0313 : BasePool := (.node gPool6p45_pool45Part0311
    gPool6p45_pool45Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0314 : BasePool := (.node gPool6p45_pool45Part0310
    gPool6p45_pool45Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0315 : BasePool := (.node gPool6p45_pool45Part0307
    gPool6p45_pool45Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0316 : BasePool := (.node gPool6p45_pool45Part0300
    gPool6p45_pool45Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0317 : BasePool := (.node gPool6p45_pool45Part0285
    gPool6p45_pool45Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0318 : BasePool := (.leaf ⟨((-343, 6776, 4720), (2824,
    -4343, 6440), (7760,
    1880, -2135)), 2, 1, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0319 : BasePool := (.leaf ⟨((-55, -3760, 7360), (5456,
    -5545, -2792), (6208, 4840,
    2519)), 2, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0320 : BasePool := (.node gPool6p45_pool45Part0318
    gPool6p45_pool45Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0321 : BasePool := (.leaf ⟨((-575, -860, -8200), (-8156,
    -1145, 692), (-1208, 8140,
    -769)), 2, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0322 : BasePool := (.leaf ⟨((4255, -5060, -4960), (7076,
    3335, 2668), (368, -5620, 6049)),
    2, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0323 : BasePool := (.node gPool6p45_pool45Part0321
    gPool6p45_pool45Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0324 : BasePool := (.node gPool6p45_pool45Part0320
    gPool6p45_pool45Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0325 : BasePool := (.leaf ⟨((-4025, -3860, -6100),
    (-7084,
    3455, 2488), (1388,
    6440, -4991)), 2, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0326 : BasePool := (.leaf ⟨((2873, 5180, 5764), (7420,
    -65,
    -3640), (-2236, 6440,
    -4673)), 2, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0327 : BasePool := (.node gPool6p45_pool45Part0325
    gPool6p45_pool45Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0328 : BasePool := (.leaf ⟨((-5279, -1700, 6128), (3772,
    5575, 4796), (-5120,
    5860, -2785)), 2, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0329 : BasePool := (.leaf ⟨((-5191, -4060, -4988), (4988,
    1505, -6416), (4060,
    -7040, 1505)), 2, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0330 : BasePool := (.node gPool6p45_pool45Part0328
    gPool6p45_pool45Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0331 : BasePool := (.node gPool6p45_pool45Part0327
    gPool6p45_pool45Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0332 : BasePool := (.node gPool6p45_pool45Part0324
    gPool6p45_pool45Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0333 : BasePool := (.leaf ⟨((2519, -1000, -7808), (-7192,
    -3625, -1856), (-3200, 7360, -1975)), 2, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0334 : BasePool := (.leaf ⟨((-4537, 3620, 5884), (580,
    -6815, 4640), (6884, 2960, 3487)), 2, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0335 : BasePool := (.node gPool6p45_pool45Part0333
    gPool6p45_pool45Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0336 : BasePool := (.leaf ⟨((-8191, 440, 1012), (88,
    -7295, 3884), (1100, 3860, 7225)), 2, 2, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0337 : BasePool := (.leaf ⟨((-841, -3760, 7312), (-7888,
    -1705,
    -1784), (2320, -7160, -3415)), 2, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0338 : BasePool := (.node gPool6p45_pool45Part0336
    gPool6p45_pool45Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0339 : BasePool := (.node gPool6p45_pool45Part0335
    gPool6p45_pool45Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0340 : BasePool := (.leaf ⟨((2233, 1780, -7756),
    (-6380, 5215, -640), (4756, 6160, 2783)), 2, 2, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0341 : BasePool := (.leaf ⟨((-3455, -776, -7468),
    (-7160, 2815, 3020), (2260, 7732, -1849)), 2, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0342 : BasePool := (.node gPool6p45_pool45Part0340
    gPool6p45_pool45Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0343 : BasePool := (.leaf ⟨((-65, -3752, 7364),
    (280, -7361, -3748), (8260, 220, 185)), 2, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0344 : BasePool := (.leaf ⟨((1505, 7472, 3196), (7840,
    -479, -2572), (-2140, 3500, -7175)), 2, 5, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0345 : BasePool := (.node gPool6p45_pool45Part0343
    gPool6p45_pool45Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0346 : BasePool := (.node gPool6p45_pool45Part0342
    gPool6p45_pool45Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0347 : BasePool := (.node gPool6p45_pool45Part0339
    gPool6p45_pool45Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0348 : BasePool := (.node gPool6p45_pool45Part0332
    gPool6p45_pool45Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0349 : BasePool := (.leaf ⟨((7735, -800, -2800), (-1760,
    5047, -6304), (2320, 6496, 4553)), 2, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0350 : BasePool := (.leaf ⟨((-2785, 7424, 2332), (-7760,
    -2465, -1420), (-580, -2668, 7801)), 2, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0351 : BasePool := (.node gPool6p45_pool45Part0349
    gPool6p45_pool45Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0352 : BasePool := (.leaf ⟨((-4345, 2156, -6692), (-5740,
    3455, 4840), (4060, 7192, -319)), 2, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0353 : BasePool := (.leaf ⟨((1865, -3760, 7120), (-7120,
    -4183, -344), (3760, -6056, -4183)), 2, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0354 : BasePool := (.node gPool6p45_pool45Part0352
    gPool6p45_pool45Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0355 : BasePool := (.node gPool6p45_pool45Part0351
    gPool6p45_pool45Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0356 : BasePool := (.leaf ⟨((3335, 3284, -6812), (7540,
    -2015, 2720), (-580, -7312, -3809)), 2, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0357 : BasePool := (.leaf ⟨((-1015, -7192, -3944), (6680,
    -3031, 3808), (-4760, -2720, 6185)), 2, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0358 : BasePool := (.node gPool6p45_pool45Part0356
    gPool6p45_pool45Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0359 : BasePool := (.leaf ⟨((-3335, 580, -7540), (5060,
    -5953, -2696), (-5620, -5704, 2047)), 2, 6, 7,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0360 : BasePool := (.leaf ⟨((1985, 3620, -7160), (3100,
    6457, 4124), (7400, -3676, 193)), 2, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0361 : BasePool := (.node gPool6p45_pool45Part0359
    gPool6p45_pool45Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0362 : BasePool := (.node gPool6p45_pool45Part0358
    gPool6p45_pool45Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0363 : BasePool := (.node gPool6p45_pool45Part0355
    gPool6p45_pool45Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0364 : BasePool := (.leaf ⟨((7585, -140, -3280), (3220,
    1927, 7364), (640, -8036, 1823)), 2,
    6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0365 : BasePool := (.leaf ⟨((65, -5572, -6104), (-5180,
    4729, -4372), (6440, 3860, -3455)), 2, 6, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0366 : BasePool := (.node gPool6p45_pool45Part0364
    gPool6p45_pool45Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0367 : BasePool := (.leaf ⟨((6905, -4276, -1532), (-4460,
    -5855, -3760), (860, 3968, -7199)), 2, 6,
    13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0368 : BasePool := (.leaf ⟨((1975, 6016, 5312), (-640,
    -5335, 6280), (8000, -1912, -809)), 2, 6, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0369 : BasePool := (.node gPool6p45_pool45Part0367
    gPool6p45_pool45Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0370 : BasePool := (.node gPool6p45_pool45Part0366
    gPool6p45_pool45Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0371 : BasePool := (.leaf ⟨((-1145, -2948, -7636), (-860,
    7711, -2848), (8140, 400, -1375)),
    2, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0372 : BasePool := (.leaf ⟨((-7585, 2540, 2080), (1420,
    -2183, 7844), (2960, 7556, 1567)), 2, 6,
    19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0373 : BasePool := (.node gPool6p45_pool45Part0371
    gPool6p45_pool45Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0374 : BasePool := (.leaf ⟨((4985, -5860, -3020), (-2500,
    1823, -7664), (6100, 5536, -673)), 2,
    6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0375 : BasePool := (.leaf ⟨((385, 4280, 7060), (-8248,
    511,
    140), (-364, -7052, 4295)), 3, 1, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0376 : BasePool := (.node gPool6p45_pool45Part0374
    gPool6p45_pool45Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0377 : BasePool := (.node gPool6p45_pool45Part0373
    gPool6p45_pool45Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0378 : BasePool := (.node gPool6p45_pool45Part0370
    gPool6p45_pool45Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0379 : BasePool := (.node gPool6p45_pool45Part0363
    gPool6p45_pool45Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0380 : BasePool := (.node gPool6p45_pool45Part0348
    gPool6p45_pool45Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0381 : BasePool := (.node gPool6p45_pool45Part0317
    gPool6p45_pool45Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0382 : BasePool := (.leaf ⟨((-2815, -5720, -5260), (6712,
    -4609, 1420), (-3916, -3788, 6215)), 3, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0383 : BasePool := (.leaf ⟨((-1345, -8060, -1240),
    (-5828,
    71,
    5860), (-5704, 1828, -5695)), 3, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0384 : BasePool := (.node gPool6p45_pool45Part0382
    gPool6p45_pool45Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0385 : BasePool := (.leaf ⟨((-2551, -6968, -3640), (3640,
    2345, -7040), (6968, -3776, 2345)), 3, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0386 : BasePool := (.leaf ⟨((4105, 6440, 3160), (-4648,
    5161,
    -4480), (-5464, 448, 6185)), 3, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0387 : BasePool := (.node gPool6p45_pool45Part0385
    gPool6p45_pool45Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0388 : BasePool := (.node gPool6p45_pool45Part0384
    gPool6p45_pool45Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0389 : BasePool := (.leaf ⟨((-503, -904, 8200), (5704,
    5897, 1000), (-5960, 5720, 265)), 3, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0390 : BasePool := (.leaf ⟨((2785, -7120, -3140), (-7648,
    -1889,
    -2500), (1436, 3748, -7225)), 3, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0391 : BasePool := (.node gPool6p45_pool45Part0389
    gPool6p45_pool45Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0392 : BasePool := (.leaf ⟨((6689, -848, -4780), (160,
    -8095, 1660), (-4852, -1436, -6535)), 3, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0393 : BasePool := (.leaf ⟨((-2615, -1120, -7760),
    (-2272,
    -7721, 1880), (-7504, 2728, 2135)), 3, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0394 : BasePool := (.node gPool6p45_pool45Part0392
    gPool6p45_pool45Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0395 : BasePool := (.node gPool6p45_pool45Part0391
    gPool6p45_pool45Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0396 : BasePool := (.node gPool6p45_pool45Part0388
    gPool6p45_pool45Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0397 : BasePool := (.leaf ⟨((-7417,
    2044, 3020), (3644, 4417, 5960), (-140, 6680, -4865)), 3, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0398 : BasePool := (.leaf ⟨((-5191, -4988,
    -4060), (-4060, -1505, 7040), (-4988, 6416, -1505)), 3, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0399 : BasePool := (.node gPool6p45_pool45Part0397
    gPool6p45_pool45Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0400 : BasePool := (.leaf ⟨((-3455,
    7508, -56), (-5740, -2681, -5308), (-4840, -2180, 6335)), 3, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0401 : BasePool := (.leaf ⟨((3265, 4196,
    6328), (6940, 1145, -4340), (-3080, 7028, -3071)), 3, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0402 : BasePool := (.node gPool6p45_pool45Part0400
    gPool6p45_pool45Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0403 : BasePool := (.node gPool6p45_pool45Part0399
    gPool6p45_pool45Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0404 : BasePool := (.leaf ⟨((-2345, 7136, 3448), (7840,
    2615, -80), (-1160, 3248, -7511)), 3, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0405 : BasePool := (.leaf ⟨((-5215,
    16, -6412), (640, 8225, -500), (6380, -812, -5191)), 3, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0406 : BasePool := (.node gPool6p45_pool45Part0404
    gPool6p45_pool45Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0407 : BasePool := (.leaf ⟨((-3905,
    -1156, 7192), (-1340, 8135, 580), (-7160, -892, -4031)), 3, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0408 : BasePool := (.leaf ⟨((2815, 5720,
    5260), (1880, 4927, -6364), (-7540, 3364, 377)), 3, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0409 : BasePool := (.node gPool6p45_pool45Part0407
    gPool6p45_pool45Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0410 : BasePool := (.node gPool6p45_pool45Part0406
    gPool6p45_pool45Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0411 : BasePool := (.node gPool6p45_pool45Part0403
    gPool6p45_pool45Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0412 : BasePool := (.node gPool6p45_pool45Part0396
    gPool6p45_pool45Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0413 : BasePool := (.leaf ⟨((-2695, -1124, -7732),
    (-1540,
    8095, -640), (7660, 1232, -2849)), 3, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0414 : BasePool := (.leaf ⟨((1735, 5300, 6100), (-3380,
    6143, -4376), (-7340, -1576, 3457)), 3, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0415 : BasePool := (.node gPool6p45_pool45Part0413
    gPool6p45_pool45Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0416 : BasePool := (.leaf ⟨((2135, -7640, -2320), (5080,
    -553, 6496), (-6160, -3104, 4553)), 3, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0417 : BasePool := (.leaf ⟨((-1505, 4988, -6416), (-4060,
    5191, 4988), (7040, 4060, 1505)), 3, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0418 : BasePool := (.node gPool6p45_pool45Part0416
    gPool6p45_pool45Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0419 : BasePool := (.node gPool6p45_pool45Part0415
    gPool6p45_pool45Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0420 : BasePool := (.leaf ⟨((6905, -1988, -4084), (-1340,
    6209, -5288), (4340, 5080, 4865)), 3, 5,
    14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0421 : BasePool := (.leaf ⟨((3415, 1784, 7312), (7160,
    1705,
    -3760), (-2320, 7888, -841)), 3, 5, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0422 : BasePool := (.node gPool6p45_pool45Part0420
    gPool6p45_pool45Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0423 : BasePool := (.leaf ⟨((-1735, -1700, -7900), (-580,
    -8033, 1856), (-8060, 944, 1567)), 3, 5,
    19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0424 : BasePool := (.leaf ⟨((3455, 2836, -6952), (-2260,
    -6905, -3940), (-7160, 3548, -2111)), 3, 5, 19,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0425 : BasePool := (.node gPool6p45_pool45Part0423
    gPool6p45_pool45Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0426 : BasePool := (.node gPool6p45_pool45Part0422
    gPool6p45_pool45Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0427 : BasePool := (.node gPool6p45_pool45Part0419
    gPool6p45_pool45Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0428 : BasePool := (.leaf ⟨((-1015, -4760, 6680), (-5800,
    -4343, -3976), (5800,
    -5176, -2807)), 3, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0429 : BasePool := (.leaf ⟨((-3455, 56, -7508), (4840,
    6335,
    -2180), (5740, -5308,
    -2681)), 3, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0430 : BasePool := (.node gPool6p45_pool45Part0428
    gPool6p45_pool45Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0431 : BasePool := (.leaf ⟨((-6815, -2320, 4060), (1120,
    -7777, -2564), (4540,
    -1564, 6727)), 3, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0432 : BasePool := (.leaf ⟨((5335, -2080, -5960), (4640,
    6583, 1856), (4280, -4544,
    5417)), 3, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0433 : BasePool := (.node gPool6p45_pool45Part0431
    gPool6p45_pool45Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0434 : BasePool := (.node gPool6p45_pool45Part0430
    gPool6p45_pool45Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0435 : BasePool := (.leaf ⟨((-2015, -6700, -4400), (-500,
    -4423, 6964),
    (-8000, 1964, 673)), 3, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0436 : BasePool := (.leaf ⟨((6185, 3160, -4480), (1960,
    5033, 6256), (5120,
    -5744, 3017)), 3, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0437 : BasePool := (.node gPool6p45_pool45Part0435
    gPool6p45_pool45Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0438 : BasePool := (.leaf ⟨((-7775, 2156, 1792), (-140,
    -5575, 6100),
    (2800, 5708, 5281)), 3, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0439 : BasePool := (.leaf ⟨((5945, -5684, 812), (140,
    -1025,
    -8200), (5740,
    5912, -641)), 3, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0440 : BasePool := (.node gPool6p45_pool45Part0438
    gPool6p45_pool45Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0441 : BasePool := (.node gPool6p45_pool45Part0437
    gPool6p45_pool45Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0442 : BasePool := (.node gPool6p45_pool45Part0434
    gPool6p45_pool45Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0443 : BasePool := (.node gPool6p45_pool45Part0427
    gPool6p45_pool45Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0444 : BasePool := (.node gPool6p45_pool45Part0412
    gPool6p45_pool45Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0445 : BasePool := (.leaf ⟨((265, -3256,
    -7592), (-5960, -5335, 2080), (-5720, 5408, -2519)), 3, 6, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0446 : BasePool := (.leaf ⟨((4553, 5104,
    -4640), (6896, -3497, 2920), (-160, -5480, -6185)), 4, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0447 : BasePool := (.node gPool6p45_pool45Part0445
    gPool6p45_pool45Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0448 : BasePool := (.leaf ⟨((2681,
    5308, 5740), (-2180, 6335, -4840), (-7508, 56, 3455)), 4, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0449 : BasePool := (.leaf ⟨((-2111, -4648,
    6500), (-4280, 6335, 3140), (-6748, -2564, -4025)), 4, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0450 : BasePool := (.node gPool6p45_pool45Part0448
    gPool6p45_pool45Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0451 : BasePool := (.node gPool6p45_pool45Part0447
    gPool6p45_pool45Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0452 : BasePool := (.leaf ⟨((-4127, 764, -7120), (6236,
    4423, -3140), (3520, -6940, -2785)), 4, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0453 : BasePool := (.leaf ⟨((5945, 4060, 4060), (-4508,
    -319, 6920), (3556, -7192, 1985)), 4, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0454 : BasePool := (.node gPool6p45_pool45Part0452
    gPool6p45_pool45Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0455 : BasePool := (.leaf ⟨((833, 3544, 7420), (-6856,
    4417,
    -1340), (-4540, -6020, 3385)), 4, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0456 : BasePool := (.leaf ⟨((1705, 5240, -6160), (1288,
    -6391, -5080), (-7984, 88, -2135)), 4, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0457 : BasePool := (.node gPool6p45_pool45Part0455
    gPool6p45_pool45Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0458 : BasePool := (.node gPool6p45_pool45Part0454
    gPool6p45_pool45Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0459 : BasePool := (.node gPool6p45_pool45Part0451
    gPool6p45_pool45Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0460 : BasePool := (.leaf ⟨((3905, -5060, -5240), (-6532,
    199, -5060), (3224, 6532, -3905)), 4, 1,
    13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0461 : BasePool := (.leaf ⟨((-3655, 7060, 2260), (7148,
    2689, 3160), (1964, 3352, -7295)), 4, 1, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0462 : BasePool := (.node gPool6p45_pool45Part0460
    gPool6p45_pool45Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0463 : BasePool := (.leaf ⟨((-5191, 6412, -500), (6380,
    5215, 640), (812, 16, -8225)), 4, 1, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0464 : BasePool := (.leaf ⟨((-5887, -116, 5800), (-4916,
    4487, -4900), (-3080, -6940, -3265)), 4, 1, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0465 : BasePool := (.node gPool6p45_pool45Part0463
    gPool6p45_pool45Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0466 : BasePool := (.node gPool6p45_pool45Part0462
    gPool6p45_pool45Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0467 : BasePool := (.leaf ⟨((1415, -6380, -5060), (2068,
    5249, -6040), (7876, -232, 2495)),
    4, 1, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0468 : BasePool := (.leaf ⟨((-1351, 2140, -7868), (-8068,
    -1505, 976), (-1180, 7840, 2335)), 4, 2,
    3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0469 : BasePool := (.node gPool6p45_pool45Part0467
    gPool6p45_pool45Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0470 : BasePool := (.leaf ⟨((-4039, 3220, -6452), (-6548,
    -4735, 1736), (-3020, 5960, 4865)), 4,
    2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0471 : BasePool := (.leaf ⟨((1985, -7160, -3620), (904,
    3905, -7228), (7972, 1340, 1721)), 4, 2, 3,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0472 : BasePool := (.node gPool6p45_pool45Part0470
    gPool6p45_pool45Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0473 : BasePool := (.node gPool6p45_pool45Part0469
    gPool6p45_pool45Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0474 : BasePool := (.node gPool6p45_pool45Part0466
    gPool6p45_pool45Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0475 : BasePool := (.node gPool6p45_pool45Part0459
    gPool6p45_pool45Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0476 : BasePool := (.leaf ⟨((-2551, 3640, -6968), (-6968,
    2345, 3776),
    (3640, 7040, 2345)), 4, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0477 : BasePool := (.leaf ⟨((-3455, -2260, 7160), (2836,
    6905, 3548), (-6952,
    3940, -2111)), 4, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0478 : BasePool := (.node gPool6p45_pool45Part0476
    gPool6p45_pool45Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0479 : BasePool := (.leaf ⟨((-1975, 640, -8000), (-6016,
    5335, 1912), (5312,
    6280, -809)), 4, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0480 : BasePool := (.leaf ⟨((-97, 1660, -8096), (6500,
    -4985, -1100), (-5104, -6380,
    -1247)), 4, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0481 : BasePool := (.node gPool6p45_pool45Part0479
    gPool6p45_pool45Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0482 : BasePool := (.node gPool6p45_pool45Part0478
    gPool6p45_pool45Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0483 : BasePool := (.leaf ⟨((4345, -4060, -5740), (196,
    6815, -4672),
    (7028, 2320, 3679)), 4, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0484 : BasePool := (.leaf ⟨((-1505, -2140, -7840), (3196,
    7175, -2572), (7472,
    -3500, -479)), 4, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0485 : BasePool := (.node gPool6p45_pool45Part0483
    gPool6p45_pool45Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0486 : BasePool := (.leaf ⟨((2465, -4640, -6380), (7216,
    -1375, 3788),
    (-3188, -6700, 3641)), 4, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0487 : BasePool := (.leaf ⟨((-7255, 1240, 3760), (-1576,
    -8105, -368),
    (3632, -1040, 7351)), 4, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0488 : BasePool := (.node gPool6p45_pool45Part0486
    gPool6p45_pool45Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0489 : BasePool := (.node gPool6p45_pool45Part0485
    gPool6p45_pool45Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0490 : BasePool := (.node gPool6p45_pool45Part0482
    gPool6p45_pool45Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0491 : BasePool := (.leaf ⟨((967, -7540, -3244),
    (3860, -2465, 6880), (-7244, -2320, 3233)), 4, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0492 : BasePool := (.leaf ⟨((-5191, -500, 6412), (812,
    -8225, 16), (6380, 640, 5215)), 4, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0493 : BasePool := (.node gPool6p45_pool45Part0491
    gPool6p45_pool45Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0494 : BasePool := (.leaf ⟨((265, -8152, -1336), (4120,
    1289, -7048), (7160, -440, 4105)), 4, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0495 : BasePool := (.leaf ⟨((4735, -6712, -916), (-680,
    641,
    -8212), (6740, 4780, -185)), 4, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0496 : BasePool := (.node gPool6p45_pool45Part0494
    gPool6p45_pool45Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0497 : BasePool := (.node gPool6p45_pool45Part0493
    gPool6p45_pool45Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0498 : BasePool := (.leaf ⟨((-6815, -3364, 3248),
    (1340, -6905, -4340), (4480, -3052, 6239)), 4, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0499 : BasePool := (.leaf ⟨((385, 2132, 7976), (-8020,
    -1799, 868), (1960, -7780, 1985)), 4, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0500 : BasePool := (.node gPool6p45_pool45Part0498
    gPool6p45_pool45Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0501 : BasePool := (.leaf ⟨((1985, -1400, 7900), (1960,
    -7807, -1876), (7780, 2324, -1543)), 4, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0502 : BasePool := (.leaf ⟨((5975, 1336, -5552), (-2360,
    7895,
    -640), (5200, 2048, 6089)), 4, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0503 : BasePool := (.node gPool6p45_pool45Part0501
    gPool6p45_pool45Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0504 : BasePool := (.node gPool6p45_pool45Part0500
    gPool6p45_pool45Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0505 : BasePool := (.node gPool6p45_pool45Part0497
    gPool6p45_pool45Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0506 : BasePool := (.node gPool6p45_pool45Part0490
    gPool6p45_pool45Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0507 : BasePool := (.node gPool6p45_pool45Part0475
    gPool6p45_pool45Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0508 : BasePool := (.node gPool6p45_pool45Part0444
    gPool6p45_pool45Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0509 : BasePool := (.node gPool6p45_pool45Part0381
    gPool6p45_pool45Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p45_pool45Part0510 : BasePool := (.node gPool6p45_pool45Part0254
    gPool6p45_pool45Part0509)

/-- Generated certificate root. -/
noncomputable def pool45 : BasePool := gPool6p45_pool45Part0510

theorem pool45_ok : poolValid 19 29 dirs19 dirs29 pool45 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
