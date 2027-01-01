/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p22 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool22` for the quad geo pool6p22 case. -/
noncomputable abbrev gPool6p22_pool22_part_0000 : BasePool := (.leaf ⟨((-4995, 990, 6510), (-1266,
    -8163, 270), (6462, -834, 5085)), 0, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0001 : BasePool := (.leaf ⟨((-5571, -1278, 5970), (4722,
    4221,
    5310), (-3870, 6990, -2115)), 0, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0002 : BasePool := (.node gPool6p22_pool22_part_0000
    gPool6p22_pool22_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0003 : BasePool := (.leaf ⟨((435, 7830, -2610), (1674,
    -2643,
    -7650), (-8082, -126, -1725)), 0, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0004 : BasePool := (.leaf ⟨((-1485, -8130, -90), (-5634,
    963, 5970),
    (-5862, 1134, -5715)), 0, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0005 : BasePool := (.node gPool6p22_pool22_part_0003
    gPool6p22_pool22_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0006 : BasePool := (.node gPool6p22_pool22_part_0002
    gPool6p22_pool22_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0007 : BasePool := (.leaf ⟨((-963, -5970, -5634), (1134,
    -5715, 5862), (-8130, -90, 1485)), 0, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0008 : BasePool := (.leaf ⟨((-3123, -4890, -5886),
    (-3114,
    -4995, 5802), (-6990, 4410, 45)), 0, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0009 : BasePool := (.node gPool6p22_pool22_part_0007
    gPool6p22_pool22_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0010 : BasePool := (.leaf ⟨((-7677, -2730, 1386), (1386,
    -6435, -4998), (2730, -4410, 6435)), 0, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0011 : BasePool := (.leaf ⟨((5715, -90, -5970), (5862,
    -1485,
    5634), (-1134, -8130, -963)), 0, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0012 : BasePool := (.node gPool6p22_pool22_part_0010
    gPool6p22_pool22_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0013 : BasePool := (.node gPool6p22_pool22_part_0009
    gPool6p22_pool22_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0014 : BasePool := (.node gPool6p22_pool22_part_0006
    gPool6p22_pool22_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0015 : BasePool := (.leaf ⟨((6723, -1350,
    -4614), (1914, -6525, 4698), (-4410, -4890, -4995)), 0, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0016 : BasePool := (.leaf ⟨((7875, 1110,
    2250), (-522, -6525, 5046), (2454, -4950, -6147)), 0, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0017 : BasePool := (.node gPool6p22_pool22_part_0015
    gPool6p22_pool22_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0018 : BasePool := (.leaf ⟨((4749, 4050,
    5418), (-6210, 5235, 1530), (-2682, -4950, 6051)), 0, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0019 : BasePool := (.leaf ⟨((-4221, -4722,
    5310), (1278, 5571, 5970), (-6990, 3870, -2115)), 0, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0020 : BasePool := (.node gPool6p22_pool22_part_0018
    gPool6p22_pool22_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0021 : BasePool := (.node gPool6p22_pool22_part_0017
    gPool6p22_pool22_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0022 : BasePool := (.leaf ⟨((-3507, -6174, 4230), (-6930,
    915, -4410), (2826, -5418, -5565)), 0, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0023 : BasePool := (.leaf ⟨((5085, -3690, -5370), (-3210,
    4509, -6138), (5670, 5862, 1341)), 0, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0024 : BasePool := (.node gPool6p22_pool22_part_0022
    gPool6p22_pool22_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0025 : BasePool := (.leaf ⟨((-2115, -3426, 7218), (-3870,
    -6093, -4026), (6990, -4410, -45)), 0, 6, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0026 : BasePool := (.leaf ⟨((8205, 738, 666), (990,
    -5565,
    -6030), (-90, 6066, -5613)), 0, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0027 : BasePool := (.node gPool6p22_pool22_part_0025
    gPool6p22_pool22_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0028 : BasePool := (.node gPool6p22_pool22_part_0024
    gPool6p22_pool22_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0029 : BasePool := (.node gPool6p22_pool22_part_0021
    gPool6p22_pool22_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0030 : BasePool := (.node gPool6p22_pool22_part_0014
    gPool6p22_pool22_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0031 : BasePool := (.leaf ⟨((-45, -5886, -5802), (-6990,
    3123, -3114), (4410, 4890, -4995)), 0, 6,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0032 : BasePool := (.leaf ⟨((-1485, -7050, 4050), (-7830,
    2349, 1218), (-2190, -3618, -7101)), 0, 6, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0033 : BasePool := (.node gPool6p22_pool22_part_0031
    gPool6p22_pool22_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0034 : BasePool := (.leaf ⟨((6045, 1422, 5454), (-5310,
    -1245, 6210), (1890, -8046, 3)), 0, 6, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0035 : BasePool := (.leaf ⟨((2205, 7578, -2454), (3210,
    1485, 7470), (7290, -2946, -2547)), 0, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0036 : BasePool := (.node gPool6p22_pool22_part_0034
    gPool6p22_pool22_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0037 : BasePool := (.node gPool6p22_pool22_part_0033
    gPool6p22_pool22_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0038 : BasePool := (.leaf ⟨((-7875, -2502, 186), (-1110,
    2925, -7650), (2250, -7314, -3123)), 0, 6,
    16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0039 : BasePool := (.leaf ⟨((5407, 2176, 5860), (-6224,
    2593, 4780), (-580, -7540, 3335)), 1, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0040 : BasePool := (.node gPool6p22_pool22_part_0038
    gPool6p22_pool22_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0041 : BasePool := (.leaf ⟨((-673, -6964, 4400), (-1964,
    4423, 6700), (-8000, -500, -2015)), 1, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0042 : BasePool := (.leaf ⟨((4225, 6700, -2360), (-6572,
    4729, 1660), (2696, 1028, 7745)), 1, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0043 : BasePool := (.node gPool6p22_pool22_part_0041
    gPool6p22_pool22_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0044 : BasePool := (.node gPool6p22_pool22_part_0040
    gPool6p22_pool22_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0045 : BasePool := (.node gPool6p22_pool22_part_0037
    gPool6p22_pool22_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0046 : BasePool := (.leaf ⟨((4025, 6500, 3140), (6748,
    -2111, -4280), (-2564, 4648, -6335)),
    1, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0047 : BasePool := (.leaf ⟨((-673, -160, -8236), (7760,
    -2785, -580), (-2764, -7780, 377)), 1, 3,
    1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0048 : BasePool := (.node gPool6p22_pool22_part_0046
    gPool6p22_pool22_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0049 : BasePool := (.leaf ⟨((-7735, 1760, -2320), (2464,
    7465, -2552), (1552, -3080, -7511)), 1,
    3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0050 : BasePool := (.leaf ⟨((-7745, -2360, 1660), (-2696,
    4225, -6572), (1028, -6700, -4729)), 1, 3, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0051 : BasePool := (.node gPool6p22_pool22_part_0049
    gPool6p22_pool22_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0052 : BasePool := (.node gPool6p22_pool22_part_0048
    gPool6p22_pool22_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0053 : BasePool := (.leaf ⟨((553, 5080, 6496), (-7640,
    -2135, 2320), (3104, -6160, 4553)),
    1, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0054 : BasePool := (.leaf ⟨((-5153, 1420, 6304), (4820,
    6215, 2540), (-4304, 5260, -4703)), 1, 3, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0055 : BasePool := (.node gPool6p22_pool22_part_0053
    gPool6p22_pool22_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0056 : BasePool := (.leaf ⟨((-8033, 580, -1856), (-1700,
    1735, 7900), (944, 8060, -1567)), 1, 3, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0057 : BasePool := (.leaf ⟨((2335, -3140, -7280), (-7196,
    -4025, -572), (-3328, 6500, -3871)), 1, 3, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0058 : BasePool := (.node gPool6p22_pool22_part_0056
    gPool6p22_pool22_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0059 : BasePool := (.node gPool6p22_pool22_part_0055
    gPool6p22_pool22_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0060 : BasePool := (.node gPool6p22_pool22_part_0052
    gPool6p22_pool22_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0061 : BasePool := (.node gPool6p22_pool22_part_0045
    gPool6p22_pool22_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0062 : BasePool := (.node gPool6p22_pool22_part_0030
    gPool6p22_pool22_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0063 : BasePool := (.leaf ⟨((-7937, -1784, -1460), (1816,
    -8063,
    -20), (-1420, -340, 8135)), 1, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0064 : BasePool := (.leaf ⟨((7225, -1100, -3860), (-4012,
    -2209,
    -6880), (-116, 7888, -2465)), 1, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0065 : BasePool := (.node gPool6p22_pool22_part_0063
    gPool6p22_pool22_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0066 : BasePool := (.leaf ⟨((3265, 6328, -4196), (-3080,
    -3071, -7028), (-6940, 4340, 1145)), 1, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0067 : BasePool := (.leaf ⟨((3625, 232, -7424), (1000,
    -8201,
    232), (-7360, -1000, -3625)), 1, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0068 : BasePool := (.node gPool6p22_pool22_part_0066
    gPool6p22_pool22_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0069 : BasePool := (.node gPool6p22_pool22_part_0065
    gPool6p22_pool22_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0070 : BasePool := (.leaf ⟨((3455, 776, -7468),
    (-7160, 2815, -3020), (2260, 7732, 1849)), 1, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0071 : BasePool := (.leaf ⟨((65, -7420, -3640), (-5180,
    -2873, 5764), (-6440, 2236, -4673)), 1, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0072 : BasePool := (.node gPool6p22_pool22_part_0070
    gPool6p22_pool22_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0073 : BasePool := (.leaf ⟨((-1145, 7636, -2948),
    (-8140, -1375, -400), (-860, 2848, 7711)), 1, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0074 : BasePool := (.leaf ⟨((7351, -3632, 1040),
    (-3760, -7255, 1240), (368, -1576, -8105)), 2, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0075 : BasePool := (.node gPool6p22_pool22_part_0073
    gPool6p22_pool22_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0076 : BasePool := (.node gPool6p22_pool22_part_0072
    gPool6p22_pool22_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0077 : BasePool := (.node gPool6p22_pool22_part_0069
    gPool6p22_pool22_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0078 : BasePool := (.leaf ⟨((-8233, -640, -344), (-640,
    4535, 6880), (-344, 6880, -4567)), 2, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0079 : BasePool := (.leaf ⟨((-1849, 5060, 6268), (-5732,
    -5345, 2624), (5660, -3760, 4705)), 2, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0080 : BasePool := (.node gPool6p22_pool22_part_0078
    gPool6p22_pool22_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0081 : BasePool := (.leaf ⟨((-671, 400, 8228), (-8128,
    -1375, -596), (1340, -8140, 505)), 2, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0082 : BasePool := (.leaf ⟨((-991, 6412, 5120), (6100,
    4025,
    -3860), (-5488, 3316, -5215)), 3, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0083 : BasePool := (.node gPool6p22_pool22_part_0081
    gPool6p22_pool22_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0084 : BasePool := (.node gPool6p22_pool22_part_0080
    gPool6p22_pool22_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0085 : BasePool := (.leaf ⟨((-3871, -572, 7280), (6500,
    -4025, 3140), (3328, 7196, 2335)), 3, 4, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0086 : BasePool := (.leaf ⟨((-185, -4780, -6740), (1420,
    6623, -4736), (8140, -1264, 673)), 3, 5, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0087 : BasePool := (.node gPool6p22_pool22_part_0085
    gPool6p22_pool22_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0088 : BasePool := (.leaf ⟨((2425, 6236, 4852), (-5860,
    -1985, 5480), (5300, -5048, 3839)), 3, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0089 : BasePool := (.leaf ⟨((-4985, 1100, -6500), (6380,
    -1247, -5104), (-1660, -8096, -97)), 3, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0090 : BasePool := (.node gPool6p22_pool22_part_0088
    gPool6p22_pool22_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0091 : BasePool := (.node gPool6p22_pool22_part_0087
    gPool6p22_pool22_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0092 : BasePool := (.node gPool6p22_pool22_part_0084
    gPool6p22_pool22_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0093 : BasePool := (.node gPool6p22_pool22_part_0077
    gPool6p22_pool22_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0094 : BasePool := (.leaf ⟨((1415, 8140, -220), (6380,
    -1247, -5104), (-5060, 704, -6497)),
    3, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0095 : BasePool := (.leaf ⟨((-435, 7830, -2610), (7830,
    -435, -2610), (-2610, -2610, -7395)), 0, 0,
    2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0096 : BasePool := (.node gPool6p22_pool22_part_0094
    gPool6p22_pool22_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0097 : BasePool := (.leaf ⟨((2755, 5510, -5510), (-7714,
    2755, -1102), (1102, 5510, 6061)), 3, 2,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0098 : BasePool := (.leaf ⟨((3625, 5800, 4640), (-5800,
    -1015, 5800), (4640, -5800, 3625)), 2, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0099 : BasePool := (.node gPool6p22_pool22_part_0097
    gPool6p22_pool22_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0100 : BasePool := (.node gPool6p22_pool22_part_0096
    gPool6p22_pool22_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0101 : BasePool := (.leaf ⟨((-1015, 5800, -5800), (-1160,
    -5887, -5684), (-8120, 116, 1537)), 3, 6,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0102 : BasePool := (.leaf ⟨((1375, 6700, -4640), (-3500,
    4735, 5800), (7360, 1000, 3625)), 1, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0103 : BasePool := (.node gPool6p22_pool22_part_0101
    gPool6p22_pool22_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0104 : BasePool := (.leaf ⟨((-1735, 8060, 580), (-3380,
    -185, -7540), (-7340, -1820, 3335)), 2, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0105 : BasePool := (.leaf ⟨((4985, -2500, 6100), (1100,
    -7225, -3860), (6500, 3140, -4025)), 2, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0106 : BasePool := (.node gPool6p22_pool22_part_0104
    gPool6p22_pool22_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0107 : BasePool := (.node gPool6p22_pool22_part_0103
    gPool6p22_pool22_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0108 : BasePool := (.node gPool6p22_pool22_part_0100
    gPool6p22_pool22_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0109 : BasePool := (.leaf ⟨((-2115, -3870, 6990), (7830,
    435, 2610), (-1590, 7290, 3555)),
    0, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0110 : BasePool := (.leaf ⟨((-1415, -6380, 5060), (5060,
    3335, 5620), (-6380, 4060, 3335)), 2, 0,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0111 : BasePool := (.node gPool6p22_pool22_part_0109
    gPool6p22_pool22_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0112 : BasePool := (.leaf ⟨((7395, 2610, -2610), (-90,
    -5715, -5970), (-3690, 5370, -5085)), 0,
    0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0113 : BasePool := (.leaf ⟨((-589, 7790, -2698), (1102,
    2755, 7714), (8170, 190, -1235)), 1, 3, 0,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0114 : BasePool := (.node gPool6p22_pool22_part_0112
    gPool6p22_pool22_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0115 : BasePool := (.node gPool6p22_pool22_part_0111
    gPool6p22_pool22_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0116 : BasePool := (.leaf ⟨((3667, -7106, -2090), (7106,
    2717, 3230), (-2090, -3230, 7315)),
    1, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0117 : BasePool := (.leaf ⟨((2643, -7650, -1674), (126,
    -1725, 8082), (-7830, -2610, -435)), 0, 3,
    4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0118 : BasePool := (.node gPool6p22_pool22_part_0116
    gPool6p22_pool22_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0119 : BasePool := (.leaf ⟨((6723, 4410, -1914), (4614,
    -4995, 4698), (1350, -4890, -6525)), 0,
    3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0120 : BasePool := (.leaf ⟨((-2835, 6030, 4890), (7746,
    2547, 1350), (-522, 5046, -6525)), 0, 4, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0121 : BasePool := (.node gPool6p22_pool22_part_0119
    gPool6p22_pool22_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0122 : BasePool := (.node gPool6p22_pool22_part_0118
    gPool6p22_pool22_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0123 : BasePool := (.node gPool6p22_pool22_part_0115
    gPool6p22_pool22_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0124 : BasePool := (.node gPool6p22_pool22_part_0108
    gPool6p22_pool22_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0125 : BasePool := (.node gPool6p22_pool22_part_0093
    gPool6p22_pool22_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0126 : BasePool := (.node gPool6p22_pool22_part_0062
    gPool6p22_pool22_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0127 : BasePool := (.leaf ⟨((-435, 7830, 2610), (-3510,
    -2541, 7038), (7470, -738, 3459)), 0, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0128 : BasePool := (.leaf ⟨((1485, 90, 8130), (7050,
    -4131,
    -1242), (4050, 7158, -819)), 0, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0129 : BasePool := (.node gPool6p22_pool22_part_0127
    gPool6p22_pool22_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0130 : BasePool := (.leaf ⟨((1495, -6440, 4960), (728,
    5129,
    6440), (-8096, -728, 1495)), 1, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0131 : BasePool := (.leaf ⟨((-769, 692, -8200), (8140,
    -1145, -860),
    (-1208, -8156, -575)), 1, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0132 : BasePool := (.node gPool6p22_pool22_part_0130
    gPool6p22_pool22_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0133 : BasePool := (.node gPool6p22_pool22_part_0129
    gPool6p22_pool22_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0134 : BasePool := (.leaf ⟨((1865, 7280, 3440), (-3440,
    3913, -6416), (-7280, 16, 3913)), 1, 5, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0135 : BasePool := (.leaf ⟨((-1505, 7072, -4004), (1040,
    -3871,
    -7228), (-8060, -1820, -185)), 1, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0136 : BasePool := (.node gPool6p22_pool22_part_0134
    gPool6p22_pool22_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0137 : BasePool := (.leaf ⟨((-6265, -5260, -1180), (3500,
    -2593, -7024), (4100, -5824, 4193)), 1, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0138 : BasePool := (.leaf ⟨((-55, -6208, 5456), (-7360,
    2519,
    2792), (-3760, -4840, -5545)), 1, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0139 : BasePool := (.node gPool6p22_pool22_part_0137
    gPool6p22_pool22_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0140 : BasePool := (.node gPool6p22_pool22_part_0136
    gPool6p22_pool22_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0141 : BasePool := (.node gPool6p22_pool22_part_0133
    gPool6p22_pool22_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0142 : BasePool := (.leaf ⟨((-8135, 1156,
    892), (1340, 3905, 7160), (580, 7192, -4031)), 1, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0143 : BasePool := (.leaf ⟨((-3335, -7076, 2668),
    (5060, -4255, -4960), (5620, -368, 6049)), 1, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0144 : BasePool := (.node gPool6p22_pool22_part_0142
    gPool6p22_pool22_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0145 : BasePool := (.leaf ⟨((-4705, -6784,
    388), (3440, -2785, -6980), (5860, -3812, 4409)), 2, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0146 : BasePool := (.leaf ⟨((-8105, 1040, 1240),
    (368, 7351, -3760), (-1576, -3632, -7255)), 3, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0147 : BasePool := (.node gPool6p22_pool22_part_0145
    gPool6p22_pool22_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0148 : BasePool := (.node gPool6p22_pool22_part_0144
    gPool6p22_pool22_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0149 : BasePool := (.leaf ⟨((-3335,
    -5620, -5060), (-2668, 6049, -4960), (7076, -368, -4255)), 3, 4, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0150 : BasePool := (.leaf ⟨((-1015,
    1160, -8120), (-8120, 1015, 1160), (1160, 8120, 1015)), 2, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0151 : BasePool := (.node gPool6p22_pool22_part_0149
    gPool6p22_pool22_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0152 : BasePool := (.leaf ⟨((2465,
    -6380, 4640), (7540, 3335, 580), (-2320, 4060, 6815)), 3, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0153 : BasePool := (.leaf ⟨((-1015, 5800,
    -5800), (-5800, 3625, 4640), (5800, 4640, 3625)), 3, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0154 : BasePool := (.node gPool6p22_pool22_part_0152
    gPool6p22_pool22_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0155 : BasePool := (.node gPool6p22_pool22_part_0151
    gPool6p22_pool22_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0156 : BasePool := (.node gPool6p22_pool22_part_0148
    gPool6p22_pool22_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0157 : BasePool := (.node gPool6p22_pool22_part_0141
    gPool6p22_pool22_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0158 : BasePool := (.leaf ⟨((-6815, -580, 4640), (-4060,
    -3335, -6380), (2320, -7540, 2465)), 4, 0, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0159 : BasePool := (.leaf ⟨((-6525, 4350, 2610), (-5046,
    -6003, -2610), (522, -3654, 7395)), 0, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0160 : BasePool := (.node gPool6p22_pool22_part_0158
    gPool6p22_pool22_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0161 : BasePool := (.leaf ⟨((-6525, -4698, -1914), (2610,
    -435, -7830), (4350, -6786, 1827)), 0, 5, 10,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0162 : BasePool := (.leaf ⟨((435, -4698, 6786), (-2610,
    -6525, -4350), (7830, -1914, -1827)), 0, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0163 : BasePool := (.node gPool6p22_pool22_part_0161
    gPool6p22_pool22_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0164 : BasePool := (.node gPool6p22_pool22_part_0160
    gPool6p22_pool22_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0165 : BasePool := (.leaf ⟨((6003, 2610, 5046), (-3654,
    7395, 522), (-4350, -2610, 6525)), 0, 3,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0166 : BasePool := (.leaf ⟨((7395, 3654, 522), (-2610,
    6003,
    -5046), (-2610, 4350, 6525)), 0, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0167 : BasePool := (.node gPool6p22_pool22_part_0165
    gPool6p22_pool22_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0168 : BasePool := (.leaf ⟨((-5795, 2090, 5510), (-5890,
    -1805, -5510), (-190, -7790, 2755)), 4, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0169 : BasePool := (.leaf ⟨((-4617, 6840, 456), (-456,
    -855,
    8208), (6840, 4560, 855)), 0, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0170 : BasePool := (.node gPool6p22_pool22_part_0168
    gPool6p22_pool22_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0171 : BasePool := (.node gPool6p22_pool22_part_0167
    gPool6p22_pool22_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0172 : BasePool := (.node gPool6p22_pool22_part_0164
    gPool6p22_pool22_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0173 : BasePool := (.leaf ⟨((-7105, -3364, 2552), (4060,
    -6815, 2320), (1160, 3248, 7511)), 1, 6,
    8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0174 : BasePool := (.leaf ⟨((-4553, -5104, -4640), (5104,
    1247, -6380), (4640, -6380, 2465)), 3, 1, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0175 : BasePool := (.node gPool6p22_pool22_part_0173
    gPool6p22_pool22_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0176 : BasePool := (.leaf ⟨((-3625, -232, -7424), (5800,
    -5249, -2668), (-4640, -6380, 2465)), 2, 6,
    8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0177 : BasePool := (.leaf ⟨((2465, -7888, -116), (-2320,
    -841, 7888), (-7540, -2320, -2465)), 2, 6, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0178 : BasePool := (.node gPool6p22_pool22_part_0176
    gPool6p22_pool22_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0179 : BasePool := (.node gPool6p22_pool22_part_0175
    gPool6p22_pool22_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0180 : BasePool := (.leaf ⟨((-7801, -2668, 580), (-580,
    3335, 7540), (-2668, 7076, -3335)),
    2, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0181 : BasePool := (.leaf ⟨((7511, 2320, -2552), (3248,
    -6815, 3364), (-1160, -4060, -7105)), 4, 2,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0182 : BasePool := (.node gPool6p22_pool22_part_0180
    gPool6p22_pool22_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0183 : BasePool := (.leaf ⟨((-7337, -2320, -3016),
    (-2320,
    -2465, 7540), (-3016, 7540, 1537)), 4,
    2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0184 : BasePool := (.leaf ⟨((3335, -5684, -4988), (-4060,
    -5945, 4060), (-6380, 812, -5191)), 4, 6, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0185 : BasePool := (.node gPool6p22_pool22_part_0183
    gPool6p22_pool22_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0186 : BasePool := (.node gPool6p22_pool22_part_0182
    gPool6p22_pool22_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0187 : BasePool := (.node gPool6p22_pool22_part_0179
    gPool6p22_pool22_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0188 : BasePool := (.node gPool6p22_pool22_part_0172
    gPool6p22_pool22_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0189 : BasePool := (.node gPool6p22_pool22_part_0157
    gPool6p22_pool22_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0190 : BasePool := (.leaf ⟨((-2115, 6990, -3870), (-1590,
    3555,
    7290), (7830, 2610, 435)), 0, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0191 : BasePool := (.leaf ⟨((-5235, 1530, 6210), (270,
    -7965, 2190),
    (6390, 1590, 4995)), 0, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0192 : BasePool := (.node gPool6p22_pool22_part_0190
    gPool6p22_pool22_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0193 : BasePool := (.leaf ⟨((-6707, 190, -4826), (-4750,
    1235, 6650),
    (874, 8170, -893)), 1, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0194 : BasePool := (.leaf ⟨((5795, 5510, 2090), (-4598,
    6061, -3230), (-3686,
    1102, 7315)), 1, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0195 : BasePool := (.node gPool6p22_pool22_part_0193
    gPool6p22_pool22_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0196 : BasePool := (.node gPool6p22_pool22_part_0192
    gPool6p22_pool22_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0197 : BasePool := (.leaf ⟨((-1235, -6650, 4750), (2470,
    -4883,
    -6194), (7790, 494, 2717)), 1, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0198 : BasePool := (.leaf ⟨((-2205, 6510, -4590), (-3210,
    -5085,
    -5670), (-7290, 270, 3885)), 0, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0199 : BasePool := (.node gPool6p22_pool22_part_0197
    gPool6p22_pool22_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0200 : BasePool := (.leaf ⟨((-5491, -5890, -1862),
    (-5662,
    5795, -1634), (2470, 190, -7885)), 2, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0201 : BasePool := (.leaf ⟨((3885, -4590, 5670), (-7290,
    -2205,
    3210), (-270, -6510, -5085)), 0, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0202 : BasePool := (.node gPool6p22_pool22_part_0200
    gPool6p22_pool22_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0203 : BasePool := (.node gPool6p22_pool22_part_0199
    gPool6p22_pool22_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0204 : BasePool := (.node gPool6p22_pool22_part_0196
    gPool6p22_pool22_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0205 : BasePool := (.leaf ⟨((7155, -2610,
    -3210), (-3510, -435, -7470), (2190, 7830, -1485)), 0, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0206 : BasePool := (.leaf ⟨((5453, 5054, 3610),
    (-5054, 6403, -1330), (-3610, -1330, 7315)), 2, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0207 : BasePool := (.node gPool6p22_pool22_part_0205
    gPool6p22_pool22_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0208 : BasePool := (.leaf ⟨((-7315, -266,
    -3838), (3610, -3325, -6650), (-1330, -7562, 3059)), 3, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0209 : BasePool := (.leaf ⟨((-5795, 5510,
    2090), (4826, 2755, 6118), (3382, 5510, -5149)), 4, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0210 : BasePool := (.node gPool6p22_pool22_part_0208
    gPool6p22_pool22_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0211 : BasePool := (.node gPool6p22_pool22_part_0207
    gPool6p22_pool22_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0212 : BasePool := (.leaf ⟨((-6435,
    1890, 4830), (4410, 6045, 3510), (-2730, 5310, -5715)), 0, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0213 : BasePool := (.leaf ⟨((-893, 4826,
    -6650), (-874, -6707, -4750), (-8170, 190, 1235)), 3, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0214 : BasePool := (.node gPool6p22_pool22_part_0212
    gPool6p22_pool22_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0215 : BasePool := (.leaf ⟨((-7315,
    -2090, 3230), (-2090, -3667, -7106), (3230, -7106, 2717)), 3, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0216 : BasePool := (.leaf ⟨((-4365,
    3690, -5970), (-6210, 1245, 5310), (3270, 7290, 2115)), 0, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0217 : BasePool := (.node gPool6p22_pool22_part_0215
    gPool6p22_pool22_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0218 : BasePool := (.node gPool6p22_pool22_part_0214
    gPool6p22_pool22_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0219 : BasePool := (.node gPool6p22_pool22_part_0211
    gPool6p22_pool22_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0220 : BasePool := (.node gPool6p22_pool22_part_0204
    gPool6p22_pool22_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0221 : BasePool := (.leaf ⟨((-7155, -2610, 3210), (3510,
    -435, 7470), (-2190, 7830, 1485)), 0, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0222 : BasePool := (.leaf ⟨((1245, -7290, 3690), (5310,
    -2115, -5970), (6210, 3270, 4365)), 0, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0223 : BasePool := (.node gPool6p22_pool22_part_0221
    gPool6p22_pool22_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0224 : BasePool := (.leaf ⟨((8135, -580, -1340), (1460,
    3335, 7420), (20, -7540, 3385)), 2, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0225 : BasePool := (.leaf ⟨((-6535, -3020, -4060),
    (-1660,
    -4985, 6380), (-4780, 5860, 3335)), 3, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0226 : BasePool := (.node gPool6p22_pool22_part_0224
    gPool6p22_pool22_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0227 : BasePool := (.node gPool6p22_pool22_part_0223
    gPool6p22_pool22_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0228 : BasePool := (.leaf ⟨((3385, -7540, -20), (-7420,
    -3335, 1460), (-1340, -580, -8135)), 3, 0,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0229 : BasePool := (.leaf ⟨((8135, 1180, 860), (-340,
    6265,
    -5380), (-1420, 5260, 6215)), 3, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0230 : BasePool := (.node gPool6p22_pool22_part_0228
    gPool6p22_pool22_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0231 : BasePool := (.leaf ⟨((-8095, 1540, 640), (-1660,
    -7745, -2360), (160, -2440, 7895)), 4, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0232 : BasePool := (.leaf ⟨((7945, 1960, -1160), (1160,
    -7105, -4060), (-1960, 3740, -7105)), 1, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0233 : BasePool := (.node gPool6p22_pool22_part_0231
    gPool6p22_pool22_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0234 : BasePool := (.node gPool6p22_pool22_part_0230
    gPool6p22_pool22_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0235 : BasePool := (.node gPool6p22_pool22_part_0227
    gPool6p22_pool22_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0236 : BasePool := (.leaf ⟨((-7175, -3500, 2140), (4100,
    -6265, 3500), (140, 4100, 7175)),
    1, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0237 : BasePool := (.leaf ⟨((7255, 1960, -3440), (1240,
    5695, 5860), (3760, -5660, 4705)), 1, 0, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0238 : BasePool := (.node gPool6p22_pool22_part_0236
    gPool6p22_pool22_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0239 : BasePool := (.leaf ⟨((2785, -3140, 7120), (-6980,
    2335, 3760), (-3440, -7280, -1865)), 1, 0,
    9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0240 : BasePool := (.leaf ⟨((-1705, 7160, -3760), (5240,
    3905, 5060), (6160, -1340, -5345)), 1, 0, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0241 : BasePool := (.node gPool6p22_pool22_part_0239
    gPool6p22_pool22_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0242 : BasePool := (.node gPool6p22_pool22_part_0238
    gPool6p22_pool22_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0243 : BasePool := (.leaf ⟨((3265, -1700, 7400), (-4900,
    -6625, 640), (5800, -4640, -3625)),
    2, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0244 : BasePool := (.leaf ⟨((6815, 4640, 580), (1120,
    -2615,
    7760), (4540, -6320, -2785)), 2, 0,
    16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0245 : BasePool := (.node gPool6p22_pool22_part_0243
    gPool6p22_pool22_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0246 : BasePool := (.leaf ⟨((8135, -1460, 20), (580,
    3335,
    7540), (-1340, -7420, 3385)), 3, 0,
    1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0247 : BasePool := (.leaf ⟨((-2825, 7640, -1400), (2360,
    -575, -7900), (-7400, -3100, -1985)), 3, 0, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0248 : BasePool := (.node gPool6p22_pool22_part_0246
    gPool6p22_pool22_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0249 : BasePool := (.node gPool6p22_pool22_part_0245
    gPool6p22_pool22_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0250 : BasePool := (.node gPool6p22_pool22_part_0242
    gPool6p22_pool22_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0251 : BasePool := (.node gPool6p22_pool22_part_0235
    gPool6p22_pool22_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0252 : BasePool := (.node gPool6p22_pool22_part_0220
    gPool6p22_pool22_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0253 : BasePool := (.node gPool6p22_pool22_part_0189
    gPool6p22_pool22_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0254 : BasePool := (.node gPool6p22_pool22_part_0126
    gPool6p22_pool22_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0255 : BasePool := (.leaf ⟨((-1495, 6040, -5440),
    (6440, -2495, -4540), (-4960, -5060, -4255)), 3, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0256 : BasePool := (.leaf ⟨((2015, -8000, 500),
    (-8000, -1975, 640), (-500, -640, -8225)), 3, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0257 : BasePool := (.node gPool6p22_pool22_part_0255
    gPool6p22_pool22_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0258 : BasePool := (.leaf ⟨((-6265, 1180,
    -5260), (-340, -8135, -1420), (-5380, -860, 6215)), 3, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0259 : BasePool := (.leaf ⟨((7895, -2360,
    -640), (2440, 7745, 1540), (160, -1660, 8095)), 3, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0260 : BasePool := (.node gPool6p22_pool22_part_0258
    gPool6p22_pool22_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0261 : BasePool := (.node gPool6p22_pool22_part_0257
    gPool6p22_pool22_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0262 : BasePool := (.leaf ⟨((6815,
    580, 4640), (-1340, -7615, 2920), (4480, -3160, -6185)), 3, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0263 : BasePool := (.leaf ⟨((-1985, 5480,
    -5860), (-1960, -6185, -5120), (-7780, 160, 2785)), 4, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0264 : BasePool := (.node gPool6p22_pool22_part_0262
    gPool6p22_pool22_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0265 : BasePool := (.leaf ⟨((8095,
    -1660, -160), (1540, 7745, -2440), (640, 2360, 7895)), 4, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0266 : BasePool := (.leaf ⟨((6147, 5046,
    2250), (4950, -6525, 1110), (2454, 522, -7875)), 0, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0267 : BasePool := (.node gPool6p22_pool22_part_0265
    gPool6p22_pool22_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0268 : BasePool := (.node gPool6p22_pool22_part_0264
    gPool6p22_pool22_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0269 : BasePool := (.node gPool6p22_pool22_part_0261
    gPool6p22_pool22_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0270 : BasePool := (.leaf ⟨((3885, -270, 7290), (-7074,
    -2157, 3690), (1782, -7974, -1245)), 0, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0271 : BasePool := (.leaf ⟨((6003, 1854, -5370), (4350,
    -6525, 2610), (-3654, -4722, -5715)), 0, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0272 : BasePool := (.node gPool6p22_pool22_part_0270
    gPool6p22_pool22_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0273 : BasePool := (.leaf ⟨((7533, -2670, -2106), (-3006,
    -2835, -7158), (1590, 7290, -3555)), 0, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0274 : BasePool := (.leaf ⟨((-5715, -2610, -5370), (4722,
    -6525, -1854), (-3654, -4350, 6003)), 0, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0275 : BasePool := (.node gPool6p22_pool22_part_0273
    gPool6p22_pool22_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0276 : BasePool := (.node gPool6p22_pool22_part_0272
    gPool6p22_pool22_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0277 : BasePool := (.leaf ⟨((-4995, 6390, 1590), (-5478,
    -2925, -5454), (-3654, -4350, 6003)), 0,
    2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0278 : BasePool := (.leaf ⟨((3555, -1590, 7290), (-6282,
    -4995, 1974), (4026, -6390, -3357)), 0, 2,
    10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0279 : BasePool := (.node gPool6p22_pool22_part_0277
    gPool6p22_pool22_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0280 : BasePool := (.leaf ⟨((6003, -5370, 1854), (-3654,
    -5715, -4722), (4350, 2610, -6525)), 0,
    2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0281 : BasePool := (.leaf ⟨((6525, 2610, 4350), (-2082,
    -5085, 6174), (4626, -5970, -3357)), 0, 2,
    18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0282 : BasePool := (.node gPool6p22_pool22_part_0280
    gPool6p22_pool22_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0283 : BasePool := (.node gPool6p22_pool22_part_0279
    gPool6p22_pool22_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0284 : BasePool := (.node gPool6p22_pool22_part_0276
    gPool6p22_pool22_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0285 : BasePool := (.node gPool6p22_pool22_part_0269
    gPool6p22_pool22_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0286 : BasePool := (.leaf ⟨((-3405, 4698, -5886), (7290,
    435, -3870),
    (-1890, -6786, -4323)), 0, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0287 : BasePool := (.leaf ⟨((3555, -6786, 3102), (-6990,
    -1827, 4014),
    (-2610, -4350, -6525)), 0, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0288 : BasePool := (.node gPool6p22_pool22_part_0286
    gPool6p22_pool22_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0289 : BasePool := (.leaf ⟨((1485, -7830, -2190), (7050,
    2349,
    -3618), (4050, -1218, 7101)), 0, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0290 : BasePool := (.leaf ⟨((-6435, 4830, 1890), (1890,
    -621, 8022),
    (4830, 6678, -621)), 0, 5, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0291 : BasePool := (.node gPool6p22_pool22_part_0289
    gPool6p22_pool22_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0292 : BasePool := (.node gPool6p22_pool22_part_0288
    gPool6p22_pool22_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0293 : BasePool := (.leaf ⟨((-6435, 462, -5166), (1890,
    7875,
    -1650), (4830, -2466, -6237)), 0, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0294 : BasePool := (.leaf ⟨((-6525, 1914, 4698), (4950,
    4077, 5214),
    (-1110, 6930, -4365)), 0, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0295 : BasePool := (.node gPool6p22_pool22_part_0293
    gPool6p22_pool22_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0296 : BasePool := (.leaf ⟨((-7105, 1160, -4060), (-3640,
    2345,
    7040), (2140, 7840, -1505)), 1, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0297 : BasePool := (.leaf ⟨((-1375, 4640, -6700), (7360,
    3625, 1000),
    (3500, -5800, -4735)), 1, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0298 : BasePool := (.node gPool6p22_pool22_part_0296
    gPool6p22_pool22_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0299 : BasePool := (.node gPool6p22_pool22_part_0295
    gPool6p22_pool22_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0300 : BasePool := (.node gPool6p22_pool22_part_0292
    gPool6p22_pool22_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0301 : BasePool := (.leaf ⟨((-4735, 3500, -5800),
    (-6700, -1375, 4640), (1000, 7360, 3625)), 1, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0302 : BasePool := (.leaf ⟨((7615, -680, -3140), (-2360,
    -6665, -4280), (-2180, 4840, -6335)), 1, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0303 : BasePool := (.node gPool6p22_pool22_part_0301
    gPool6p22_pool22_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0304 : BasePool := (.leaf ⟨((-4865, 4120, 5260),
    (5960, -265, 5720), (3020, 7160, -2815)), 1, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0305 : BasePool := (.leaf ⟨((-5975, 3640, -4400), (-2360,
    4225, 6700), (5200, 6100, -2015)), 1, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0306 : BasePool := (.node gPool6p22_pool22_part_0304
    gPool6p22_pool22_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0307 : BasePool := (.node gPool6p22_pool22_part_0303
    gPool6p22_pool22_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0308 : BasePool := (.leaf ⟨((6185, -3160,
    -4480), (2920, 7615, -1340), (4640, -580, 6815)), 1, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0309 : BasePool := (.leaf ⟨((7895, 2360, -640),
    (-2440, 7745, -1540), (160, 1660, 8095)), 1, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0310 : BasePool := (.node gPool6p22_pool22_part_0308
    gPool6p22_pool22_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0311 : BasePool := (.leaf ⟨((6335, 1160, 5180),
    (-5080, -1015, 6440), (1540, -8120, -65)), 1, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0312 : BasePool := (.leaf ⟨((-6535, -1660, -4780),
    (-3020, -4985, 5860), (-4060, 6380, 3335)), 1, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0313 : BasePool := (.node gPool6p22_pool22_part_0311
    gPool6p22_pool22_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0314 : BasePool := (.node gPool6p22_pool22_part_0310
    gPool6p22_pool22_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0315 : BasePool := (.node gPool6p22_pool22_part_0307
    gPool6p22_pool22_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0316 : BasePool := (.node gPool6p22_pool22_part_0300
    gPool6p22_pool22_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0317 : BasePool := (.node gPool6p22_pool22_part_0285
    gPool6p22_pool22_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0318 : BasePool := (.leaf ⟨((-7585, -2080, 2540), (640,
    5335, 6280), (-3220, 5960, -4735)), 1, 0, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0319 : BasePool := (.leaf ⟨((-7175, 2140, 3500), (140,
    7175,
    -4100), (-4100, -3500, -6265)), 2, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0320 : BasePool := (.node gPool6p22_pool22_part_0318
    gPool6p22_pool22_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0321 : BasePool := (.leaf ⟨((-3335, 7420, 1460), (-7540,
    -3385, -20), (580, -1340, 8135)), 2, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0322 : BasePool := (.leaf ⟨((-7615, -2920, -1340), (3160,
    -6185, -4480), (580, -4640, 6815)), 2, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0323 : BasePool := (.node gPool6p22_pool22_part_0321
    gPool6p22_pool22_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0324 : BasePool := (.node gPool6p22_pool22_part_0320
    gPool6p22_pool22_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0325 : BasePool := (.leaf ⟨((-4985, 4540, -4780), (3380,
    -3385, -6740), (-5660, -6020, 185)), 2, 0, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0326 : BasePool := (.leaf ⟨((-1025, 1000, -8140), (8200,
    265, -1000), (140, -8200, -1025)), 2, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0327 : BasePool := (.node gPool6p22_pool22_part_0325
    gPool6p22_pool22_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0328 : BasePool := (.leaf ⟨((7945, -1960, -1160), (-1160,
    -7105, 4060), (-1960, -3740, -7105)), 3, 0, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0329 : BasePool := (.leaf ⟨((3905, -5240, 5060), (-7160,
    -1705, 3760), (-1340, -6160, -5345)), 3, 0, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0330 : BasePool := (.node gPool6p22_pool22_part_0328
    gPool6p22_pool22_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0331 : BasePool := (.node gPool6p22_pool22_part_0327
    gPool6p22_pool22_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0332 : BasePool := (.node gPool6p22_pool22_part_0324
    gPool6p22_pool22_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0333 : BasePool := (.leaf ⟨((-2615, 7760, 1120), (-6320,
    -2785, 4540), (4640, 580,
    6815)), 3, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0334 : BasePool := (.leaf ⟨((-4865, 1460, -6520), (6220,
    3935, -3760), (2440, -7120,
    -3415)), 4, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0335 : BasePool := (.node gPool6p22_pool22_part_0333
    gPool6p22_pool22_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0336 : BasePool := (.leaf ⟨((2345, -1160, 7840), (3640,
    -7105, -2140), (7040,
    4060, -1505)), 4, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0337 : BasePool := (.leaf ⟨((1975, -7360, 3200), (7360,
    2975, 2300), (-3200, 2300,
    7265)), 4, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0338 : BasePool := (.node gPool6p22_pool22_part_0336
    gPool6p22_pool22_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0339 : BasePool := (.node gPool6p22_pool22_part_0335
    gPool6p22_pool22_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0340 : BasePool := (.leaf ⟨((4985, 2500, 6100), (-1100,
    -7225, 3860),
    (6500, -3140, -4025)), 4, 0, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0341 : BasePool := (.leaf ⟨((-7827, -2286, -1350), (2610,
    -7395, -2610),
    (-486, -2898, 7725)), 0, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0342 : BasePool := (.node gPool6p22_pool22_part_0340
    gPool6p22_pool22_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0343 : BasePool := (.leaf ⟨((-7101, -3618, -2190),
    (-1218,
    -2349,
    7830), (-4050, 7050, 1485)), 0, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0344 : BasePool := (.leaf ⟨((6525, 4950, -1110), (5046,
    -6147, 2250),
    (522, -2454, -7875)), 0, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0345 : BasePool := (.node gPool6p22_pool22_part_0343
    gPool6p22_pool22_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0346 : BasePool := (.node gPool6p22_pool22_part_0342
    gPool6p22_pool22_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0347 : BasePool := (.node gPool6p22_pool22_part_0339
    gPool6p22_pool22_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0348 : BasePool := (.node gPool6p22_pool22_part_0332
    gPool6p22_pool22_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0349 : BasePool := (.leaf ⟨((-6003, -5454,
    -1590), (-4350, 2925, 6390), (-3654, 5478, -4995)), 0, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0350 : BasePool := (.leaf ⟨((2349, -1218,
    7830), (-7218, -3699, 1590), (3270, -7290, -2115)), 0, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0351 : BasePool := (.node gPool6p22_pool22_part_0349
    gPool6p22_pool22_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0352 : BasePool := (.leaf ⟨((5715,
    5370, 2610), (3654, -6003, 4350), (4722, -1854, -6525)), 0, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0353 : BasePool := (.leaf ⟨((-3885, 5670,
    4590), (5994, -483, 5670), (4158, 5994, -3885)), 0, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0354 : BasePool := (.node gPool6p22_pool22_part_0352
    gPool6p22_pool22_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0355 : BasePool := (.node gPool6p22_pool22_part_0351
    gPool6p22_pool22_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0356 : BasePool := (.leaf ⟨((6525,
    4350, 2610), (1854, -6003, 5370), (4722, -3654, -5715)), 0, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0357 : BasePool := (.leaf ⟨((-1683, 4806,
    -6510), (8070, 1485, -990), (594, -6558, -4995)), 0, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0358 : BasePool := (.node gPool6p22_pool22_part_0356
    gPool6p22_pool22_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0359 : BasePool := (.leaf ⟨((-7827, -486,
    -2610), (1350, -7725, -2610), (-2286, -2898, 7395)), 0, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0360 : BasePool := (.leaf ⟨((6723, 1914,
    4410), (-1350, -6525, 4890), (4614, -4698, -4995)), 0, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0361 : BasePool := (.node gPool6p22_pool22_part_0359
    gPool6p22_pool22_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0362 : BasePool := (.node gPool6p22_pool22_part_0358
    gPool6p22_pool22_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0363 : BasePool := (.node gPool6p22_pool22_part_0355
    gPool6p22_pool22_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0364 : BasePool := (.leaf ⟨((6867, 1806, -4230), (4590,
    -2205, 6510), (294, -7758, -2835)), 0, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0365 : BasePool := (.leaf ⟨((-5373, -4830, -4014),
    (-5886,
    5715, 1002), (2190, 3510, -7155)), 0, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0366 : BasePool := (.node gPool6p22_pool22_part_0364
    gPool6p22_pool22_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0367 : BasePool := (.leaf ⟨((3123, -6990, 3114), (5886,
    45,
    -5802), (4890, 4410, 4995)), 0, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0368 : BasePool := (.leaf ⟨((8205, -990, 90), (-738,
    -5565,
    6066), (-666, -6030, -5613)), 0, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0369 : BasePool := (.node gPool6p22_pool22_part_0367
    gPool6p22_pool22_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0370 : BasePool := (.node gPool6p22_pool22_part_0366
    gPool6p22_pool22_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0371 : BasePool := (.leaf ⟨((7725, 2610, 1350), (-2898,
    7395, 2286), (-486, -2610, 7827)), 0, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0372 : BasePool := (.leaf ⟨((-7965, 1590, 1530), (1098,
    -2115, 7914), (1914, 7830, 1827)), 0, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0373 : BasePool := (.node gPool6p22_pool22_part_0371
    gPool6p22_pool22_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0374 : BasePool := (.leaf ⟨((7725, 2610, -1350), (1278,
    435,
    8154), (2646, -7830, 3)), 0, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0375 : BasePool := (.leaf ⟨((1245,
    7290, -3690), (1782, -3885, -7074), (-7974, 270, -2157)), 0, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0376 : BasePool := (.node gPool6p22_pool22_part_0374
    gPool6p22_pool22_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0377 : BasePool := (.node gPool6p22_pool22_part_0373
    gPool6p22_pool22_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0378 : BasePool := (.node gPool6p22_pool22_part_0370
    gPool6p22_pool22_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0379 : BasePool := (.node gPool6p22_pool22_part_0363
    gPool6p22_pool22_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0380 : BasePool := (.node gPool6p22_pool22_part_0348
    gPool6p22_pool22_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0381 : BasePool := (.node gPool6p22_pool22_part_0317
    gPool6p22_pool22_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0382 : BasePool := (.leaf ⟨((3069, -6450, 4158), (7470,
    1485, -3210), (1758, 4950,
    6381)), 0, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0383 : BasePool := (.leaf ⟨((4131, -2670, 6642), (-6030,
    2835, 4890), (-3858, -7290,
    -531)), 0, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0384 : BasePool := (.node gPool6p22_pool22_part_0382
    gPool6p22_pool22_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0385 : BasePool := (.leaf ⟨((-1053, 7650, -2946), (-354,
    2925, 7722), (8190, 1110,
    -45)), 0, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0386 : BasePool := (.leaf ⟨((-4995, -3114, -5802),
    (-4890,
    -3123, 5886), (-4410, 6990,
    45)), 0, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0387 : BasePool := (.node gPool6p22_pool22_part_0385
    gPool6p22_pool22_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0388 : BasePool := (.node gPool6p22_pool22_part_0384
    gPool6p22_pool22_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0389 : BasePool := (.leaf ⟨((1725, -2142, 7794), (2610,
    -7395, -2610), (7650,
    3006, -867)), 0, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0390 : BasePool := (.leaf ⟨((-7875, 522, -2454), (-1110,
    6525, 4950), (2250, 5046,
    -6147)), 0, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0391 : BasePool := (.node gPool6p22_pool22_part_0389
    gPool6p22_pool22_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0392 : BasePool := (.leaf ⟨((1485, -6558, 4806), (990,
    4995,
    6510), (-8070, -594,
    1683)), 0, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0393 : BasePool := (.leaf ⟨((-5715, 2610, -5370), (-4830,
    2349, 6282), (3510, 7482, -99)),
    0, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0394 : BasePool := (.node gPool6p22_pool22_part_0392
    gPool6p22_pool22_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0395 : BasePool := (.node gPool6p22_pool22_part_0391
    gPool6p22_pool22_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0396 : BasePool := (.node gPool6p22_pool22_part_0388
    gPool6p22_pool22_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0397 : BasePool := (.leaf ⟨((1485, -8130, -90), (4050,
    819,
    -7158), (7050,
    1242, 4131)), 0, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0398 : BasePool := (.leaf ⟨((-2835, 7530, 1890), (4230,
    -189, 7098), (6510, 3402,
    -3789)), 0, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0399 : BasePool := (.node gPool6p22_pool22_part_0397
    gPool6p22_pool22_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0400 : BasePool := (.leaf ⟨((-7875, 462, 2466), (1890,
    6435,
    4830), (-1650, 5166,
    -6237)), 0, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0401 : BasePool := (.leaf ⟨((-2835, 1890, -7530), (-6510,
    3789, 3402), (4230, 7098,
    189)), 0, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0402 : BasePool := (.node gPool6p22_pool22_part_0400
    gPool6p22_pool22_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0403 : BasePool := (.node gPool6p22_pool22_part_0399
    gPool6p22_pool22_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0404 : BasePool := (.leaf ⟨((-7725, -666, 2862), (2250,
    3837, 6966),
    (-1890, 7290, -3405)), 0, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0405 : BasePool := (.leaf ⟨((2835, -2238, 7434), (1890,
    7875, 1650),
    (-7530, 1134, 3213)), 0, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0406 : BasePool := (.node gPool6p22_pool22_part_0404
    gPool6p22_pool22_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0407 : BasePool := (.leaf ⟨((-3885, 5670, 4590), (5670,
    5619, -2142),
    (-4590, 2142, -6531)), 0, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0408 : BasePool := (.leaf ⟨((-4995, 4614, 4698), (4410,
    6723, -1914),
    (-4890, 1350, -6525)), 0, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0409 : BasePool := (.node gPool6p22_pool22_part_0407
    gPool6p22_pool22_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0410 : BasePool := (.node gPool6p22_pool22_part_0406
    gPool6p22_pool22_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0411 : BasePool := (.node gPool6p22_pool22_part_0403
    gPool6p22_pool22_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0412 : BasePool := (.node gPool6p22_pool22_part_0396
    gPool6p22_pool22_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0413 : BasePool := (.leaf ⟨((-1245, 7974,
    -1782), (3690, 2157, 7074), (7290, 270, -3885)), 0, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0414 : BasePool := (.leaf ⟨((435, -1278, 8154),
    (-2610, 7725, 1350), (-7830, -2646, 3)), 0, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0415 : BasePool := (.node gPool6p22_pool22_part_0413
    gPool6p22_pool22_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0416 : BasePool := (.leaf ⟨((-4995, 5106, -4158),
    (-6210, -1917, 5106), (2190, 6210, 4995)), 0, 6, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0417 : BasePool := (.leaf ⟨((7295, -2260, -3160),
    (-3860, -3455, -6440), (440, 7160, -4105)), 1, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0418 : BasePool := (.node gPool6p22_pool22_part_0416
    gPool6p22_pool22_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0419 : BasePool := (.node gPool6p22_pool22_part_0415
    gPool6p22_pool22_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0420 : BasePool := (.leaf ⟨((1985,
    3620, 7160), (4060, -6815, 2320), (6920, 2960, -3415)), 1, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0421 : BasePool := (.leaf ⟨((7585, -140,
    3280), (-1420, -7585, 2960), (2960, -3280, -6985)), 1, 0, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0422 : BasePool := (.node gPool6p22_pool22_part_0420
    gPool6p22_pool22_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0423 : BasePool := (.leaf ⟨((-7265,
    3760, 1180), (-80, -2615, 7840), (3940, 6880, 2335)), 1, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0424 : BasePool := (.leaf ⟨((-575, -2360,
    7900), (-7640, -2825, -1400), (3100, -7400, -1985)), 1, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0425 : BasePool := (.node gPool6p22_pool22_part_0423
    gPool6p22_pool22_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0426 : BasePool := (.node gPool6p22_pool22_part_0422
    gPool6p22_pool22_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0427 : BasePool := (.node gPool6p22_pool22_part_0419
    gPool6p22_pool22_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0428 : BasePool := (.leaf ⟨((-6985, 4400, -400), (-400,
    -1375, -8140), (-4400, -6860, 1375)), 1, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0429 : BasePool := (.leaf ⟨((-3935, -2720, -6740),
    (-5440,
    6185, 680), (4820, 4760, -4735)), 1, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0430 : BasePool := (.node gPool6p22_pool22_part_0428
    gPool6p22_pool22_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0431 : BasePool := (.leaf ⟨((-7255, -1960, -3440),
    (-1240,
    -5695, 5860), (-3760, 5660, 4705)), 2, 0, 8,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0432 : BasePool := (.leaf ⟨((-4025, -3860, -6100), (3140,
    -7225, 2500), (-6500, -1100, 4985)), 2, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0433 : BasePool := (.node gPool6p22_pool22_part_0431
    gPool6p22_pool22_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0434 : BasePool := (.node gPool6p22_pool22_part_0430
    gPool6p22_pool22_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0435 : BasePool := (.leaf ⟨((-6985, -4400, -400), (400,
    -1375, 8140), (-4400, 6860, 1375)), 3, 0,
    17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0436 : BasePool := (.leaf ⟨((-2979, 4878, -5970), (-3378,
    -6579, -3690), (-6930, 1110, 4365)), 0, 1, 4,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0437 : BasePool := (.node gPool6p22_pool22_part_0435
    gPool6p22_pool22_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0438 : BasePool := (.leaf ⟨((-3507, -2826, -6930),
    (-4230,
    -5565, 4410), (-6174, 5418, 915)), 0, 1,
    9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0439 : BasePool := (.leaf ⟨((819, -7758, 2730), (-6942,
    819,
    4410), (-4410, -2730, -6435)), 0, 1, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0440 : BasePool := (.node gPool6p22_pool22_part_0438
    gPool6p22_pool22_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0441 : BasePool := (.node gPool6p22_pool22_part_0437
    gPool6p22_pool22_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0442 : BasePool := (.node gPool6p22_pool22_part_0434
    gPool6p22_pool22_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0443 : BasePool := (.node gPool6p22_pool22_part_0427
    gPool6p22_pool22_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0444 : BasePool := (.node gPool6p22_pool22_part_0412
    gPool6p22_pool22_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0445 : BasePool := (.leaf ⟨((-6861, -2610, -3798), (3870,
    435,
    -7290), (2502, -7830, 861)), 0, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0446 : BasePool := (.leaf ⟨((7677, 2730, 1386), (1386,
    -6435, 4998),
    (2730, -4410, -6435)), 0, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0447 : BasePool := (.node gPool6p22_pool22_part_0445
    gPool6p22_pool22_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0448 : BasePool := (.leaf ⟨((-6381, 4950, -1758), (3210,
    1485,
    -7470), (-4158, -6450, -3069)), 0, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0449 : BasePool := (.leaf ⟨((3885, -7290, -270), (-1782,
    -1245,
    7974), (-7074, -3690, -2157)), 0, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0450 : BasePool := (.node gPool6p22_pool22_part_0448
    gPool6p22_pool22_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0451 : BasePool := (.node gPool6p22_pool22_part_0447
    gPool6p22_pool22_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0452 : BasePool := (.leaf ⟨((3837, 2250, 6966),
    (-666, -7725, 2862), (7290, -1890, -3405)), 0, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0453 : BasePool := (.leaf ⟨((1677, -4410, 6786),
    (3114, -6045, -4698), (7470, 3510, 435)), 0, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0454 : BasePool := (.node gPool6p22_pool22_part_0452
    gPool6p22_pool22_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0455 : BasePool := (.leaf ⟨((-2115, 1590, -7830),
    (-1098, 7965, 1914), (7914, 1530, -1827)), 0, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0456 : BasePool := (.leaf ⟨((2979, -5970, 4878), (-6930,
    -4365, -1110), (3378, -3690, -6579)), 0, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0457 : BasePool := (.node gPool6p22_pool22_part_0455
    gPool6p22_pool22_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0458 : BasePool := (.node gPool6p22_pool22_part_0454
    gPool6p22_pool22_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0459 : BasePool := (.node gPool6p22_pool22_part_0451
    gPool6p22_pool22_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0460 : BasePool := (.leaf ⟨((2979,
    -6930, 3378), (-5970, -4365, -3690), (4878, -1110, -6579)), 0, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0461 : BasePool := (.leaf ⟨((5715,
    3510, 4830), (-1002, 7155, -4014), (-5886, 2190, 5373)), 0, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0462 : BasePool := (.node gPool6p22_pool22_part_0460
    gPool6p22_pool22_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0463 : BasePool := (.leaf ⟨((-5571,
    5970, 1278), (-3870, -2115, -6990), (-4722, -5310, 4221)), 0, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0464 : BasePool := (.leaf ⟨((4995,
    -6390, 1590), (-5478, -2925, 5454), (-3654, -4350, -6003)), 0, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0465 : BasePool := (.node gPool6p22_pool22_part_0463
    gPool6p22_pool22_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0466 : BasePool := (.node gPool6p22_pool22_part_0462
    gPool6p22_pool22_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0467 : BasePool := (.leaf ⟨((8163, -990, -834), (-1266,
    -4995, -6462), (270, 6510, -5085)), 0, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0468 : BasePool := (.leaf ⟨((-6861, -3870, -2502),
    (-2610,
    -435, 7830), (-3798, 7290, -861)), 0, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0469 : BasePool := (.node gPool6p22_pool22_part_0467
    gPool6p22_pool22_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0470 : BasePool := (.leaf ⟨((7725, 2610, 1350), (1278,
    435,
    -8154), (-2646, 7830, 3)), 0, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0471 : BasePool := (.leaf ⟨((7101, 3270, 2682), (630,
    4365,
    -6990), (-4182, 6210, 3501)), 0, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0472 : BasePool := (.node gPool6p22_pool22_part_0470
    gPool6p22_pool22_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0473 : BasePool := (.node gPool6p22_pool22_part_0469
    gPool6p22_pool22_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0474 : BasePool := (.node gPool6p22_pool22_part_0466
    gPool6p22_pool22_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0475 : BasePool := (.node gPool6p22_pool22_part_0459
    gPool6p22_pool22_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0476 : BasePool := (.leaf ⟨((2349, -7050, 3618), (7830,
    1485, -2190), (1218, 4050, 7101)),
    0, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0477 : BasePool := (.leaf ⟨((-7155, -3210, -2610),
    (-4122,
    5085, 5046), (-354, 5670, -6003)), 0,
    3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0478 : BasePool := (.node gPool6p22_pool22_part_0476
    gPool6p22_pool22_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0479 : BasePool := (.leaf ⟨((5715, -4830, 3510), (-2610,
    2349, 7482), (-5370, -6282, 99)), 0,
    5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0480 : BasePool := (.leaf ⟨((5235, -6210, -1530), (4050,
    4749, -5418), (4950, 2682, 6051)), 0, 5, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0481 : BasePool := (.node gPool6p22_pool22_part_0479
    gPool6p22_pool22_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0482 : BasePool := (.node gPool6p22_pool22_part_0478
    gPool6p22_pool22_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0483 : BasePool := (.leaf ⟨((6045, 162, -5634), (1890,
    7725,
    2250), (5310, -2934, 5613)), 0,
    5, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0484 : BasePool := (.leaf ⟨((-3885, 7290, 270), (-7290,
    -3891, 162), (270, -162, 8259)), 0, 5, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0485 : BasePool := (.node gPool6p22_pool22_part_0483
    gPool6p22_pool22_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0486 : BasePool := (.leaf ⟨((-7875, 522, 2454), (-1110,
    6525, -4950), (-2250, -5046, -6147)), 0, 6,
    8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0487 : BasePool := (.leaf ⟨((-2115, -3870, -6990), (5970,
    -5571, 1278), (-5310, -4722, 4221)), 0, 6, 8,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0488 : BasePool := (.node gPool6p22_pool22_part_0486
    gPool6p22_pool22_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0489 : BasePool := (.node gPool6p22_pool22_part_0485
    gPool6p22_pool22_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0490 : BasePool := (.node gPool6p22_pool22_part_0482
    gPool6p22_pool22_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0491 : BasePool := (.leaf ⟨((7395, -3006, -2142), (-2610,
    -867, -7794), (2610, 7650,
    -1725)), 0, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0492 : BasePool := (.leaf ⟨((-4995, 3654, 5478), (1590,
    -6003, 5454), (6390, 4350, 2925)),
    0, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0493 : BasePool := (.node gPool6p22_pool22_part_0491
    gPool6p22_pool22_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0494 : BasePool := (.leaf ⟨((-6435, -4998, -1386),
    (-4410,
    6435, -2730), (2730, -1386,
    -7677)), 0, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0495 : BasePool := (.leaf ⟨((-435, 6786, -4698), (3870,
    4323, 5886), (7290, -1890,
    -3405)), 0, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0496 : BasePool := (.node gPool6p22_pool22_part_0494
    gPool6p22_pool22_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0497 : BasePool := (.node gPool6p22_pool22_part_0493
    gPool6p22_pool22_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0498 : BasePool := (.leaf ⟨((4995, 4410, 4890), (4614,
    -6723, 1350),
    (4698, 1914, -6525)), 0, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0499 : BasePool := (.leaf ⟨((99, -3510, 7482), (5370,
    5715,
    2610), (-6282,
    4830, 2349)), 0, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0500 : BasePool := (.node gPool6p22_pool22_part_0498
    gPool6p22_pool22_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0501 : BasePool := (.leaf ⟨((6867, 4590, -294), (-1806,
    2205, -7758), (-4230,
    6510, 2835)), 0, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0502 : BasePool := (.leaf ⟨((-861, -7290, 3798), (-7830,
    -435, -2610), (2502, -3870,
    -6861)), 0, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0503 : BasePool := (.node gPool6p22_pool22_part_0501
    gPool6p22_pool22_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0504 : BasePool := (.node gPool6p22_pool22_part_0500
    gPool6p22_pool22_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0505 : BasePool := (.node gPool6p22_pool22_part_0497
    gPool6p22_pool22_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0506 : BasePool := (.node gPool6p22_pool22_part_0490
    gPool6p22_pool22_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0507 : BasePool := (.node gPool6p22_pool22_part_0475
    gPool6p22_pool22_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0508 : BasePool := (.node gPool6p22_pool22_part_0444
    gPool6p22_pool22_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0509 : BasePool := (.node gPool6p22_pool22_part_0381
    gPool6p22_pool22_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p22_pool22_part_0510 : BasePool := (.node gPool6p22_pool22_part_0254
    gPool6p22_pool22_part_0509)

/-- Generated certificate root. -/
noncomputable def pool22 : BasePool := gPool6p22_pool22_part_0510

theorem pool22_ok : poolValid 19 29 dirs19 dirs29 pool22 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
