/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p64 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool64` for the quad geo pool5p64 case. -/
noncomputable abbrev gPool5p64_pool64_part_0000 : BasePool := (.leaf ⟨((-3529, -5278, -1630),
    (-5230,
    3815, -1030), (1778, 746, -6265)), 1, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0001 : BasePool := (.leaf ⟨((-1225, 6350, 1070), (-5362,
    -1609,
    3410), (3566, -238, 5495)), 1, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0002 : BasePool := (.node gPool5p64_pool64_part_0000
    gPool5p64_pool64_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0003 : BasePool := (.leaf ⟨((3655, 4990, 2170), (1870,
    1303,
    -6146), (-5110, 4046, -697)), 1, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0004 : BasePool := (.leaf ⟨((-505, 4730, -4510), (4730,
    -2857,
    -3526), (-4510, -3526, -3193)), 1, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0005 : BasePool := (.node gPool5p64_pool64_part_0003
    gPool5p64_pool64_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0006 : BasePool := (.node gPool5p64_pool64_part_0002
    gPool5p64_pool64_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0007 : BasePool := (.leaf ⟨((4825, 1234, -4262),
    (4430, -985, 4730), (250, -6362, -1559)), 1, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0008 : BasePool := (.leaf ⟨((905, -4030, 5090), (4510,
    4087, 2434), (-4670, 3166, 3337)), 1, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0009 : BasePool := (.node gPool5p64_pool64_part_0007
    gPool5p64_pool64_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0010 : BasePool := (.leaf ⟨((-1015, -622, 6446), (-6430,
    -679, -1078), (770, -6490, -505)), 1, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0011 : BasePool := (.leaf ⟨((6457, -770, -826), (770,
    -505,
    6490), (-826, -6490, -407)), 2, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0012 : BasePool := (.node gPool5p64_pool64_part_0010
    gPool5p64_pool64_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0013 : BasePool := (.node gPool5p64_pool64_part_0009
    gPool5p64_pool64_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0014 : BasePool := (.node gPool5p64_pool64_part_0006
    gPool5p64_pool64_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0015 : BasePool := (.leaf ⟨((-2857, -5074,
    3010), (-5074, 407, -4130), (3010, -4130, -4105)), 2, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0016 : BasePool := (.leaf ⟨((-985, 2830, 5830),
    (-706, 5815, -2942), (-6442, -1070, -569)), 4, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0017 : BasePool := (.node gPool5p64_pool64_part_0015
    gPool5p64_pool64_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0018 : BasePool := (.leaf ⟨((-3655, -5210,
    1570), (4730, -3977, -2186), (2690, -86, 5977)), 4, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0019 : BasePool := (.leaf ⟨((6455, 490, 1030),
    (1030, -5047, -4054), (490, 4154, -5047)), 4, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0020 : BasePool := (.node gPool5p64_pool64_part_0018
    gPool5p64_pool64_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0021 : BasePool := (.node gPool5p64_pool64_part_0017
    gPool5p64_pool64_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0022 : BasePool := (.leaf ⟨((3863,
    -1234, 5150), (1934, 6263, 50), (-4930, 1490, 4055)), 1, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0023 : BasePool := (.leaf ⟨((-1625, 5122,
    3754), (-6050, -71, -2522), (-1930, -4090, 4745)), 1, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0024 : BasePool := (.node gPool5p64_pool64_part_0022
    gPool5p64_pool64_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0025 : BasePool := (.leaf ⟨((775,
    -2666, 5938), (-6070, -2455, -310), (2350, -5462, -2759)), 1, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0026 : BasePool := (.leaf ⟨((-5977,
    1114, -2450), (1414, 6377, -550), (2290, -1030, -6055)), 4, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0027 : BasePool := (.node gPool5p64_pool64_part_0025
    gPool5p64_pool64_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0028 : BasePool := (.node gPool5p64_pool64_part_0024
    gPool5p64_pool64_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0029 : BasePool := (.node gPool5p64_pool64_part_0021
    gPool5p64_pool64_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0030 : BasePool := (.node gPool5p64_pool64_part_0014
    gPool5p64_pool64_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0031 : BasePool := (.leaf ⟨((-5495, -1070, -3410), (3566,
    -1225, -5362), (238, -6350, 1609)), 1, 2,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0032 : BasePool := (.leaf ⟨((-2473, -4090, -4486), (1370,
    -5095, 3890), (-5914, 530, 2777)), 1, 3, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0033 : BasePool := (.node gPool5p64_pool64_part_0031
    gPool5p64_pool64_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0034 : BasePool := (.leaf ⟨((-4871, 2050, 3878), (-1778,
    4375, -4546), (-4010, -4430, -2695)), 2, 3,
    10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0035 : BasePool := (.leaf ⟨((-2087, -6166, 770), (-5866,
    1687, -2390), (2050, -1450, -6055)), 4, 1, 10,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0036 : BasePool := (.node gPool5p64_pool64_part_0034
    gPool5p64_pool64_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0037 : BasePool := (.node gPool5p64_pool64_part_0033
    gPool5p64_pool64_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0038 : BasePool := (.leaf ⟨((3625, 4250, -3430), (-1078,
    -3479, -5450), (-5354, 3578,
    -1225)), 4, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0039 : BasePool := (.leaf ⟨((-2521, -6022, 590), (-5770,
    2585, 1730), (-1822, 146,
    -6295)), 1, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0040 : BasePool := (.node gPool5p64_pool64_part_0038
    gPool5p64_pool64_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0041 : BasePool := (.leaf ⟨((3337, -2434, 5090), (3166,
    -4087, -4030), (4670,
    4510, -905)), 4, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0042 : BasePool := (.leaf ⟨((-1771, -5428, 3220), (3772,
    1771, 5060), (-5060, 3220,
    2645)), 2, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0043 : BasePool := (.node gPool5p64_pool64_part_0041
    gPool5p64_pool64_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0044 : BasePool := (.node gPool5p64_pool64_part_0040
    gPool5p64_pool64_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0045 : BasePool := (.node gPool5p64_pool64_part_0037
    gPool5p64_pool64_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0046 : BasePool := (.leaf ⟨((-5161, 302, -4030), (-3250,
    3575,
    4430), (2402, 5486, -2665)), 1, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0047 : BasePool := (.leaf ⟨((-5095, 3890, 1370), (-3778,
    -3529,
    -4030), (-1654, -3922, 4985)), 1, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0048 : BasePool := (.node gPool5p64_pool64_part_0046
    gPool5p64_pool64_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0049 : BasePool := (.leaf ⟨((6455, -490, -1030), (-182,
    5401, -3710), (1126, 3682, 5305)), 1, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0050 : BasePool := (.leaf ⟨((5495, -2710, 2330), (2902,
    889,
    -5810), (2086, 5902, 1945)), 1, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0051 : BasePool := (.node gPool5p64_pool64_part_0049
    gPool5p64_pool64_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0052 : BasePool := (.node gPool5p64_pool64_part_0048
    gPool5p64_pool64_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0053 : BasePool := (.leaf ⟨((569, 6530, 58), (-3058,
    215, 5794), (5770, -530, 3065)), 2, 3, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0054 : BasePool := (.leaf ⟨((4615, -554, 4622), (-1430,
    6025,
    2150), (-4430, -2522, 4121)), 2, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0055 : BasePool := (.node gPool5p64_pool64_part_0053
    gPool5p64_pool64_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0056 : BasePool := (.leaf ⟨((-505, 6490, -770), (-1078,
    679,
    6430), (6446, 622, 1015)), 4, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0057 : BasePool := (.leaf ⟨((5063, -4034, 1030), (-1966,
    -887, 6190),
    (-3670, -5090, -1895)), 4, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0058 : BasePool := (.node gPool5p64_pool64_part_0056
    gPool5p64_pool64_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0059 : BasePool := (.node gPool5p64_pool64_part_0055
    gPool5p64_pool64_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0060 : BasePool := (.node gPool5p64_pool64_part_0052
    gPool5p64_pool64_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0061 : BasePool := (.node gPool5p64_pool64_part_0045
    gPool5p64_pool64_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0062 : BasePool := (.node gPool5p64_pool64_part_0030
    gPool5p64_pool64_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0063 : BasePool := (.leaf ⟨((-1895, -2890, 5570), (118,
    5801, 3050), (-6274, 982, -1625)), 4, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0064 : BasePool := (.leaf ⟨((4055, -50, -5150), (-5150,
    -103, -4054), (-50, 6554, -103)), 4, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0065 : BasePool := (.node gPool5p64_pool64_part_0063
    gPool5p64_pool64_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0066 : BasePool := (.leaf ⟨((-4039, 5102, -790), (-4270,
    -3865, -3130), (-2902, -1414, 5705)), 1, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0067 : BasePool := (.leaf ⟨((-295, 5518, 3526), (-1010,
    3449, -5482), (-6470, -790, 695)), 4, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0068 : BasePool := (.node gPool5p64_pool64_part_0066
    gPool5p64_pool64_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0069 : BasePool := (.node gPool5p64_pool64_part_0065
    gPool5p64_pool64_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0070 : BasePool := (.leaf ⟨((-215, -530, -6530), (-4558,
    -4681, 530), (-4706, 4558, -215)), 1, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0071 : BasePool := (.leaf ⟨((-905, -6490, 170), (6442,
    -919,
    -790), (806, 58, 6505)), 4, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0072 : BasePool := (.node gPool5p64_pool64_part_0070
    gPool5p64_pool64_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0073 : BasePool := (.leaf ⟨((4779, 2340, -3828), (4380,
    -3645, 3240), (-972, -4920, -4221)), 0, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0074 : BasePool := (.leaf ⟨((5033, 2330, 3494), (-3370,
    5495, 1190), (-2506, -2710, 5417)), 1, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0075 : BasePool := (.node gPool5p64_pool64_part_0073
    gPool5p64_pool64_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0076 : BasePool := (.node gPool5p64_pool64_part_0072
    gPool5p64_pool64_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0077 : BasePool := (.node gPool5p64_pool64_part_0069
    gPool5p64_pool64_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0078 : BasePool := (.leaf ⟨((2473, -5570, -2414), (5150,
    3305, -2350), (3214, -1010, 5623)), 1, 3,
    8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0079 : BasePool := (.leaf ⟨((6343, 1510, -674), (-1370,
    6295, 1210), (926, -1030, 6407)), 1, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0080 : BasePool := (.node gPool5p64_pool64_part_0078
    gPool5p64_pool64_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0081 : BasePool := (.leaf ⟨((3271, 3022, 4810), (-5090,
    -905, 4030), (2522, -5746, 1895)), 1, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0082 : BasePool := (.leaf ⟨((-2105, 6190, -470), (4898,
    1961, 3890), (3814, 898, -5255)), 1, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0083 : BasePool := (.node gPool5p64_pool64_part_0081
    gPool5p64_pool64_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0084 : BasePool := (.node gPool5p64_pool64_part_0080
    gPool5p64_pool64_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0085 : BasePool := (.leaf ⟨((-5305, -3682, -1126),
    (-3710,
    5401, -182), (1030, 490, -6455)), 1, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0086 : BasePool := (.leaf ⟨((6295, 1510, 1030), (-1370,
    6343, -926), (-1210, 674, 6407)), 1, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0087 : BasePool := (.node gPool5p64_pool64_part_0085
    gPool5p64_pool64_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0088 : BasePool := (.leaf ⟨((695, 6110, 2270), (-5650,
    1703,
    -2854), (-3250, -1654, 5447)), 1, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0089 : BasePool := (.leaf ⟨((-5545, -3058, 1694), (3410,
    -5431, 1358), (770, 2030, 6185)), 1, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0090 : BasePool := (.node gPool5p64_pool64_part_0088
    gPool5p64_pool64_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0091 : BasePool := (.node gPool5p64_pool64_part_0087
    gPool5p64_pool64_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0092 : BasePool := (.node gPool5p64_pool64_part_0084
    gPool5p64_pool64_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0093 : BasePool := (.node gPool5p64_pool64_part_0077
    gPool5p64_pool64_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0094 : BasePool := (.leaf ⟨((775, -3446, -5522), (-1430,
    5335, -3530), (6350, 1622, -121)),
    1, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0095 : BasePool := (.leaf ⟨((-185, 6538, -434), (-6230,
    -41,
    2038), (2030, 470, 6215)), 1, 6, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0096 : BasePool := (.node gPool5p64_pool64_part_0094
    gPool5p64_pool64_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0097 : BasePool := (.leaf ⟨((-6055, -2290, -1030),
    (-2450,
    5977, 1114), (550, 1414, -6377)), 1, 6,
    19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0098 : BasePool := (.leaf ⟨((887, 5090, -4034), (-6190,
    1895, 1030), (1966, 3670, 5063)), 2, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0099 : BasePool := (.node gPool5p64_pool64_part_0097
    gPool5p64_pool64_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0100 : BasePool := (.node gPool5p64_pool64_part_0096
    gPool5p64_pool64_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0101 : BasePool := (.leaf ⟨((-569, -1070, -6442), (-2942,
    5815, -706), (5830, 2830, -985)), 2, 2,
    4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0102 : BasePool := (.leaf ⟨((-4345, -4870, 610), (-4474,
    4265, 2182), (-2018, 1030, -6151)), 2, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0103 : BasePool := (.node gPool5p64_pool64_part_0101
    gPool5p64_pool64_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0104 : BasePool := (.leaf ⟨((5993, 2330, -1274), (-1190,
    -455, -6430), (-2374, 6110, 7)), 2, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0105 : BasePool := (.leaf ⟨((-4375, -4774, 1018), (-2570,
    3415, 4970), (-4150, 2918, -4151)), 2, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0106 : BasePool := (.node gPool5p64_pool64_part_0104
    gPool5p64_pool64_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0107 : BasePool := (.node gPool5p64_pool64_part_0103
    gPool5p64_pool64_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0108 : BasePool := (.node gPool5p64_pool64_part_0100
    gPool5p64_pool64_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0109 : BasePool := (.leaf ⟨((-4745, -1490, -4270), (-910,
    6377, -1214), (4430, -286,
    -4823)), 2, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0110 : BasePool := (.leaf ⟨((1655, -5698, -2786), (-4690,
    839, -4502), (4270, 3130,
    -3865)), 2, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0111 : BasePool := (.node gPool5p64_pool64_part_0109
    gPool5p64_pool64_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0112 : BasePool := (.leaf ⟨((-3625, 5354, 1078), (-3430,
    -1225, -5450), (-4250,
    -3578, 3479)), 2, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0113 : BasePool := (.leaf ⟨((3095, 4802, 3214), (5410,
    -3689, 302), (2030, 2510,
    -5705)), 2, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0114 : BasePool := (.node gPool5p64_pool64_part_0112
    gPool5p64_pool64_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0115 : BasePool := (.node gPool5p64_pool64_part_0111
    gPool5p64_pool64_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0116 : BasePool := (.leaf ⟨((71, -6050, 2522), (5122,
    1625,
    3754),
    (-4090, 1930, 4745)), 3, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0117 : BasePool := (.leaf ⟨((-985, -4730, 4430), (2966,
    3655, 4562), (-5762,
    2690, 1591)), 3, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0118 : BasePool := (.node gPool5p64_pool64_part_0116
    gPool5p64_pool64_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0119 : BasePool := (.leaf ⟨((1031, -6350, -1258), (3842,
    -425, 5294), (-5210,
    -1570, 3655)), 3, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0120 : BasePool := (.leaf ⟨((-55, -6410, 1370), (-6358,
    -281, -1570), (1594, -1342,
    -6215)), 3, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0121 : BasePool := (.node gPool5p64_pool64_part_0119
    gPool5p64_pool64_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0122 : BasePool := (.node gPool5p64_pool64_part_0118
    gPool5p64_pool64_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0123 : BasePool := (.node gPool5p64_pool64_part_0115
    gPool5p64_pool64_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0124 : BasePool := (.node gPool5p64_pool64_part_0108
    gPool5p64_pool64_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0125 : BasePool := (.node gPool5p64_pool64_part_0093
    gPool5p64_pool64_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0126 : BasePool := (.node gPool5p64_pool64_part_0062
    gPool5p64_pool64_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0127 : BasePool := (.leaf ⟨((-743, 6074,
    2350), (-3274, -2393, 5150), (5630, -590, 3305)), 3, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0128 : BasePool := (.leaf ⟨((3575, 1594, 5258),
    (4570, -4345, -1790), (3050, 4642, -3481)), 3, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0129 : BasePool := (.node gPool5p64_pool64_part_0127
    gPool5p64_pool64_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0130 : BasePool := (.leaf ⟨((1399, 4670, 4382),
    (-1918, 4585, -4274), (-6110, -370, 2345)), 4, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0131 : BasePool := (.leaf ⟨((3415, 2570, 4970), (-4774,
    4375, 1018), (-2918, -4150, 4151)), 4, 2, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0132 : BasePool := (.node gPool5p64_pool64_part_0130
    gPool5p64_pool64_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0133 : BasePool := (.node gPool5p64_pool64_part_0129
    gPool5p64_pool64_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0134 : BasePool := (.leaf ⟨((3193, 2450, 5174),
    (-4430, -2695, 4010), (3626, -5450, 343)), 4, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0135 : BasePool := (.leaf ⟨((2359, 3710, 4862), (5762,
    -3095, -434), (2050, 4430, -4375)), 4, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0136 : BasePool := (.node gPool5p64_pool64_part_0134
    gPool5p64_pool64_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0137 : BasePool := (.leaf ⟨((6055, 2510, -70), (818,
    -1799, 6250), (2374, -5782, -1975)), 4, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0138 : BasePool := (.leaf ⟨((-313, 2134, 6190), (-6134,
    -2263,
    470), (2290, -5770, 2105)), 4, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0139 : BasePool := (.node gPool5p64_pool64_part_0137
    gPool5p64_pool64_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0140 : BasePool := (.node gPool5p64_pool64_part_0136
    gPool5p64_pool64_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0141 : BasePool := (.node gPool5p64_pool64_part_0133
    gPool5p64_pool64_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0142 : BasePool := (.leaf ⟨((2935, 5234,
    -2638), (-1630, -2105, -5990), (-5630, 3338, 359)), 4, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0143 : BasePool := (.leaf ⟨((-4825, -4262,
    1234), (250, 1559, 6362), (-4430, 4730, -985)), 4, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0144 : BasePool := (.node gPool5p64_pool64_part_0142
    gPool5p64_pool64_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0145 : BasePool := (.leaf ⟨((-5335, -3446,
    -1622), (-1430, -775, 6350), (-3530, 5522, -121)), 4, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0146 : BasePool := (.leaf ⟨((-5321, 2350,
    -3022), (2578, 6025, 146), (2830, -1070, -5815)), 2, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0147 : BasePool := (.node gPool5p64_pool64_part_0145
    gPool5p64_pool64_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0148 : BasePool := (.node gPool5p64_pool64_part_0144
    gPool5p64_pool64_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0149 : BasePool := (.leaf ⟨((1625, 4430, -4550), (-2626,
    4745, 3682), (5782, 910, 2951)), 2, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0150 : BasePool := (.leaf ⟨((919,
    -6350, -1342), (6158, 425, 2206), (-2050, -1570, 6025)), 2, 3, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0151 : BasePool := (.node gPool5p64_pool64_part_0149
    gPool5p64_pool64_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0152 : BasePool := (.leaf ⟨((1961,
    3890, -4898), (-898, 5255, 3814), (6190, -470, 2105)), 2, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0153 : BasePool := (.leaf ⟨((6455, -226,
    -1118), (-530, 5095, -4090), (1010, 4118, 4999)), 2, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0154 : BasePool := (.node gPool5p64_pool64_part_0152
    gPool5p64_pool64_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0155 : BasePool := (.node gPool5p64_pool64_part_0151
    gPool5p64_pool64_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0156 : BasePool := (.node gPool5p64_pool64_part_0148
    gPool5p64_pool64_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0157 : BasePool := (.node gPool5p64_pool64_part_0141
    gPool5p64_pool64_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0158 : BasePool := (.leaf ⟨((-4871, -4010, 1778), (-3878,
    2695, -4546), (2050, -4430, -4375)), 2, 3, 19,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0159 : BasePool := (.leaf ⟨((-6089, 770, 2302), (2402,
    1015,
    6014), (350, 6430, -1225)), 3, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0160 : BasePool := (.node gPool5p64_pool64_part_0158
    gPool5p64_pool64_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0161 : BasePool := (.leaf ⟨((3031, -5810, 158), (-5342,
    -2855, -2506), (2290, 1030, -6055)), 2, 2, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0162 : BasePool := (.leaf ⟨((4135, -4334, -2662), (-1870,
    1895, -5990), (4730, 4538, -41)), 2, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0163 : BasePool := (.node gPool5p64_pool64_part_0161
    gPool5p64_pool64_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0164 : BasePool := (.node gPool5p64_pool64_part_0160
    gPool5p64_pool64_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0165 : BasePool := (.leaf ⟨((2473, 5570, 2414), (-5150,
    3305, -2350), (-3214, -1010, 5623)), 4, 2,
    1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0166 : BasePool := (.leaf ⟨((4937, 4090, 1366), (4310,
    -4745, -1370), (134, 1930, -6263)), 4, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0167 : BasePool := (.node gPool5p64_pool64_part_0165
    gPool5p64_pool64_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0168 : BasePool := (.leaf ⟨((2455, 5210, -3130), (-218,
    3449, 5570), (6074, -1982, 1465)), 4, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0169 : BasePool := (.leaf ⟨((6329, 1678, 310), (-530,
    3065,
    -5770), (-1622, 5546, 3095)), 4, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0170 : BasePool := (.node gPool5p64_pool64_part_0168
    gPool5p64_pool64_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0171 : BasePool := (.node gPool5p64_pool64_part_0167
    gPool5p64_pool64_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0172 : BasePool := (.node gPool5p64_pool64_part_0164
    gPool5p64_pool64_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0173 : BasePool := (.leaf ⟨((-5945, 734, -2662), (-530,
    -6505, -610), (-2710, -338, 5959)), 4, 6,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0174 : BasePool := (.leaf ⟨((4535, 3274, 3418), (-4730,
    3305, 3110), (-170, -4618, 4649)), 4, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0175 : BasePool := (.node gPool5p64_pool64_part_0173
    gPool5p64_pool64_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0176 : BasePool := (.leaf ⟨((2329, -1730, -5878), (-5822,
    -2585, -1546), (-1910, 5770, -2455)), 2, 2, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0177 : BasePool := (.leaf ⟨((-217, -5594, 3410), (6506,
    217,
    770), (-770, 3410, 5545)), 3, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0178 : BasePool := (.node gPool5p64_pool64_part_0176
    gPool5p64_pool64_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0179 : BasePool := (.node gPool5p64_pool64_part_0175
    gPool5p64_pool64_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0180 : BasePool := (.leaf ⟨((7, 6110, -2374), (6430, 455,
    1190), (1274, -2330, -5993)), 4, 2, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0181 : BasePool := (.leaf ⟨((4937, -4310, -134), (-4090,
    -4745, 1930), (-1366, -1370, -6263)), 4, 2, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0182 : BasePool := (.node gPool5p64_pool64_part_0180
    gPool5p64_pool64_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0183 : BasePool := (.leaf ⟨((4073, 1790, 4814), (-2830,
    -4345, 4010), (4286, -4570, -1927)), 1, 2,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0184 : BasePool := (.leaf ⟨((-4249, -4990, 118), (4382,
    -3655, 3226), (-2390, 2170, 5705)), 2, 2, 2,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0185 : BasePool := (.node gPool5p64_pool64_part_0183
    gPool5p64_pool64_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0186 : BasePool := (.node gPool5p64_pool64_part_0182
    gPool5p64_pool64_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0187 : BasePool := (.node gPool5p64_pool64_part_0179
    gPool5p64_pool64_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0188 : BasePool := (.node gPool5p64_pool64_part_0172
    gPool5p64_pool64_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0189 : BasePool := (.node gPool5p64_pool64_part_0157
    gPool5p64_pool64_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0190 : BasePool := (.leaf ⟨((5447, 70, 3646), (-1450,
    6055,
    2050),
    (-3346, -2510, 5047)), 4, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0191 : BasePool := (.leaf ⟨((-3017, -5650, 1394), (5390,
    -3305, -1730),
    (2194, 350, 6167)), 4, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0192 : BasePool := (.node gPool5p64_pool64_part_0190
    gPool5p64_pool64_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0193 : BasePool := (.leaf ⟨((-1945, 5902, 2086), (5810,
    889,
    2902),
    (2330, 2710, -5495)), 4, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0194 : BasePool := (.leaf ⟨((-985, -5830, -2830), (1126,
    2665, -5882), (6382,
    -1370, 601)), 1, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0195 : BasePool := (.node gPool5p64_pool64_part_0193
    gPool5p64_pool64_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0196 : BasePool := (.node gPool5p64_pool64_part_0192
    gPool5p64_pool64_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0197 : BasePool := (.leaf ⟨((3305, -590, -5630), (-3698,
    -5161,
    -1630), (-4286, 3998, -2935)), 4, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0198 : BasePool := (.leaf ⟨((475, 6232, -1976), (3800,
    1349,
    5168),
    (5320, -1520, -3515)), 1, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0199 : BasePool := (.node gPool5p64_pool64_part_0197
    gPool5p64_pool64_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0200 : BasePool := (.leaf ⟨((-55, 4130, -5090), (5950,
    2167,
    1694),
    (2750, -4606, -3767)), 2, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0201 : BasePool := (.leaf ⟨((-3655, -1870, 5110), (-4990,
    -1303, -4046),
    (2170, -6146, -697)), 2, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0202 : BasePool := (.node gPool5p64_pool64_part_0200
    gPool5p64_pool64_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0203 : BasePool := (.node gPool5p64_pool64_part_0199
    gPool5p64_pool64_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0204 : BasePool := (.node gPool5p64_pool64_part_0196
    gPool5p64_pool64_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0205 : BasePool := (.leaf ⟨((3305, -5150, -2350),
    (590, -2393, 6074), (-5630, -3274, -743)), 3, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0206 : BasePool := (.leaf ⟨((-2115, -4920, -3780),
    (-1944, -3267, 5340), (-5892, 2844, -405)), 0, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0207 : BasePool := (.node gPool5p64_pool64_part_0205
    gPool5p64_pool64_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0208 : BasePool := (.leaf ⟨((1927, 4570, 4286),
    (-4010, 4345, -2830), (-4814, -1790, 4073)), 2, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0209 : BasePool := (.leaf ⟨((-295, 6470, -1010),
    (3526, -695, -5482), (-5518, -790, -3449)), 2, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0210 : BasePool := (.node gPool5p64_pool64_part_0208
    gPool5p64_pool64_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0211 : BasePool := (.node gPool5p64_pool64_part_0207
    gPool5p64_pool64_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0212 : BasePool := (.leaf ⟨((-2633,
    -5990, -394), (4090, -2105, 4670), (-4394, 1630, 4583)), 2, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0213 : BasePool := (.leaf ⟨((-2935, 5630,
    1630), (2638, -359, 5990), (5234, 3338, -2105)), 2, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0214 : BasePool := (.node gPool5p64_pool64_part_0212
    gPool5p64_pool64_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0215 : BasePool := (.leaf ⟨((407, 826,
    -6490), (-826, 6457, 770), (6490, 770, 505)), 3, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0216 : BasePool := (.leaf ⟨((3305, 5530, -1210),
    (-2906, 455, -5858), (-4858, 3490, 2681)), 3, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0217 : BasePool := (.node gPool5p64_pool64_part_0215
    gPool5p64_pool64_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0218 : BasePool := (.node gPool5p64_pool64_part_0214
    gPool5p64_pool64_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0219 : BasePool := (.node gPool5p64_pool64_part_0211
    gPool5p64_pool64_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0220 : BasePool := (.node gPool5p64_pool64_part_0204
    gPool5p64_pool64_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0221 : BasePool := (.leaf ⟨((-1433, 3590, -5294), (-2710,
    -5255, -2830), (-5794, 1570, 2633)), 3, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0222 : BasePool := (.leaf ⟨((-1225, -1922, 6146), (6350,
    679, 1478), (-1070, 6230, 1735)), 3, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0223 : BasePool := (.node gPool5p64_pool64_part_0221
    gPool5p64_pool64_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0224 : BasePool := (.leaf ⟨((4055, -5150, 50), (4930,
    3863,
    -1934), (1490, 1234, 6263)), 3, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0225 : BasePool := (.leaf ⟨((-55,
    -974, 6482), (-3730, 5335, 770), (-5390, -3682, -599)), 3, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0226 : BasePool := (.node gPool5p64_pool64_part_0224
    gPool5p64_pool64_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0227 : BasePool := (.node gPool5p64_pool64_part_0223
    gPool5p64_pool64_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0228 : BasePool := (.leaf ⟨((-905, 6410, -1030), (-6278,
    -1129, -1510), (-1654, 778, 6295)), 4, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0229 : BasePool := (.leaf ⟨((-4937, 134, 4310), (-1366,
    -6263, -1370), (4090, -1930, 4745)), 4, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0230 : BasePool := (.node gPool5p64_pool64_part_0228
    gPool5p64_pool64_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0231 : BasePool := (.leaf ⟨((3113, -4766, 3250), (2434,
    -2263, -5650), (5230, 3890, 695)), 4, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0232 : BasePool := (.leaf ⟨((-697, 6454, 910), (2954,
    -503,
    5830), (5810, 1030, -2855)), 4, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0233 : BasePool := (.node gPool5p64_pool64_part_0231
    gPool5p64_pool64_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0234 : BasePool := (.node gPool5p64_pool64_part_0230
    gPool5p64_pool64_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0235 : BasePool := (.node gPool5p64_pool64_part_0227
    gPool5p64_pool64_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0236 : BasePool := (.leaf ⟨((6455, 490, 1030), (182,
    5401,
    -3710), (-1126, 3682, 5305)), 4, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0237 : BasePool := (.leaf ⟨((1625, -6350, 70), (3682,
    1001,
    5330), (-5174, -1282, 3815)), 4, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0238 : BasePool := (.node gPool5p64_pool64_part_0236
    gPool5p64_pool64_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0239 : BasePool := (.leaf ⟨((1415, 5770, 2770), (-3638,
    -1609, 5210), (5266, -2662, 2855)), 4, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0240 : BasePool := (.leaf ⟨((3383, -5570, 706), (1870,
    1895,
    5990), (-5294, -2890, 2567)), 4, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0241 : BasePool := (.node gPool5p64_pool64_part_0239
    gPool5p64_pool64_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0242 : BasePool := (.node gPool5p64_pool64_part_0238
    gPool5p64_pool64_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0243 : BasePool := (.leaf ⟨((1303, -4990, 4046), (-1870,
    3655, 5110), (-6146, -2170, -697)), 4, 3, 19,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0244 : BasePool := (.leaf ⟨((-839, 4502, -4690), (-3130,
    3865, 4270), (5698, 2786, 1655)), 4, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0245 : BasePool := (.node gPool5p64_pool64_part_0243
    gPool5p64_pool64_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0246 : BasePool := (.leaf ⟨((-2455, -4418, 4174), (-3890,
    4601, 2582), (-4670, -1510, -4345)), 4, 6, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0247 : BasePool := (.leaf ⟨((6215, 434, 2038), (-2030,
    -185,
    6230), (470, -6538, -41)), 2, 6, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0248 : BasePool := (.node gPool5p64_pool64_part_0246
    gPool5p64_pool64_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0249 : BasePool := (.node gPool5p64_pool64_part_0245
    gPool5p64_pool64_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0250 : BasePool := (.node gPool5p64_pool64_part_0242
    gPool5p64_pool64_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0251 : BasePool := (.node gPool5p64_pool64_part_0235
    gPool5p64_pool64_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0252 : BasePool := (.node gPool5p64_pool64_part_0220
    gPool5p64_pool64_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0253 : BasePool := (.node gPool5p64_pool64_part_0189
    gPool5p64_pool64_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0254 : BasePool := (.node gPool5p64_pool64_part_0126
    gPool5p64_pool64_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0255 : BasePool := (.leaf ⟨((1927, -4570, -4286),
    (4010, 4345, -2830), (4814, -1790, 4073)), 3, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0256 : BasePool := (.leaf ⟨((-3577, -2510, -4886),
    (-3170, 5705, -610), (4486, 2030, -4327)), 4, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0257 : BasePool := (.node gPool5p64_pool64_part_0255
    gPool5p64_pool64_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0258 : BasePool := (.leaf ⟨((5255, -1570,
    -3590), (3394, 4825, 2858), (1958, -4150, 4681)), 2, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0259 : BasePool := (.leaf ⟨((5305, -3850, -50),
    (-3850, -5303, -154), (50, 154, -6553)), 3, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0260 : BasePool := (.node gPool5p64_pool64_part_0258
    gPool5p64_pool64_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0261 : BasePool := (.node gPool5p64_pool64_part_0257
    gPool5p64_pool64_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0262 : BasePool := (.leaf ⟨((-4633, 2294,
    4030), (2294, -3817, 4810), (4030, 4810, 1895)), 2, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0263 : BasePool := (.leaf ⟨((-3065, 530, -5770),
    (3430, -5095, -2290), (-4670, -4090, 2105)), 4, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0264 : BasePool := (.node gPool5p64_pool64_part_0262
    gPool5p64_pool64_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0265 : BasePool := (.leaf ⟨((-455, 3490,
    -5530), (-5858, -2681, -1210), (-2906, 4858, 3305)), 2, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0266 : BasePool := (.leaf ⟨((1049, 6218,
    -1790), (-6470, 985, -370), (-82, 1826, 6295)), 2, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0267 : BasePool := (.node gPool5p64_pool64_part_0265
    gPool5p64_pool64_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0268 : BasePool := (.node gPool5p64_pool64_part_0264
    gPool5p64_pool64_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0269 : BasePool := (.node gPool5p64_pool64_part_0261
    gPool5p64_pool64_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0270 : BasePool := (.leaf ⟨((4999, -4030, 1318), (-2882,
    -1735, 5626), (-3110, -4870, -3095)), 3, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0271 : BasePool := (.leaf ⟨((2455, -5914, 1402), (1030,
    1895, 6190), (-5990, -2098, 1639)), 3, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0272 : BasePool := (.node gPool5p64_pool64_part_0270
    gPool5p64_pool64_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0273 : BasePool := (.leaf ⟨((6265, -1870, 470), (-1922,
    -5929, 2030), (-154, -2078, -6215)), 4, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0274 : BasePool := (.leaf ⟨((-2473, 3214, -5150), (-2414,
    -5623, -2350), (-5570, 1010, 3305)), 4, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0275 : BasePool := (.node gPool5p64_pool64_part_0273
    gPool5p64_pool64_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0276 : BasePool := (.node gPool5p64_pool64_part_0272
    gPool5p64_pool64_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0277 : BasePool := (.leaf ⟨((2695, -1310, -5830), (-5950,
    -1177, -2486), (-550, 6314, -1673)), 2, 5, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0278 : BasePool := (.leaf ⟨((-3065, 4474, -3682), (-5530,
    -1015, 3370), (1730, 4682, 4249)), 2, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0279 : BasePool := (.node gPool5p64_pool64_part_0277
    gPool5p64_pool64_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0280 : BasePool := (.leaf ⟨((4633, -4030, -2294), (4030,
    1895, 4810), (-2294, -4810, 3817)), 3, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0281 : BasePool := (.leaf ⟨((4825, 4262, 1234), (-250,
    -1559, 6362), (4430, -4730, -985)), 3, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0282 : BasePool := (.node gPool5p64_pool64_part_0280
    gPool5p64_pool64_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0283 : BasePool := (.node gPool5p64_pool64_part_0279
    gPool5p64_pool64_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0284 : BasePool := (.node gPool5p64_pool64_part_0276
    gPool5p64_pool64_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0285 : BasePool := (.node gPool5p64_pool64_part_0269
    gPool5p64_pool64_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0286 : BasePool := (.leaf ⟨((-1225, -3566, -5362), (1070,
    -5495, 3410), (-6350, -238,
    1609)), 3, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0287 : BasePool := (.leaf ⟨((1895, 3670, -5090), (5654,
    -3305, -278), (-2722, -4310,
    -4121)), 4, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0288 : BasePool := (.node gPool5p64_pool64_part_0286
    gPool5p64_pool64_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0289 : BasePool := (.leaf ⟨((5465, -3470, 1030), (-818,
    -3001, -5770), (3526,
    4682, -2935)), 4, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0290 : BasePool := (.leaf ⟨((2665, 5882, -1126), (1370,
    601,
    6382), (5830, -2830,
    -985)), 4, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0291 : BasePool := (.node gPool5p64_pool64_part_0289
    gPool5p64_pool64_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0292 : BasePool := (.node gPool5p64_pool64_part_0288
    gPool5p64_pool64_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0293 : BasePool := (.leaf ⟨((1735, 2882, -5626), (-4030,
    4999, 1318),
    (4870, 3110, 3095)), 4, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0294 : BasePool := (.leaf ⟨((-4105, 4438, -2534), (1190,
    3991, 5062), (4970,
    2710, -3305)), 4, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0295 : BasePool := (.node gPool5p64_pool64_part_0293
    gPool5p64_pool64_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0296 : BasePool := (.leaf ⟨((-4105, 4130, 3010), (-4130,
    -407, -5074),
    (-3010, -5074, 2857)), 2, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0297 : BasePool := (.leaf ⟨((6407, -1030, -926), (-1210,
    -6295, -1370),
    (-674, 1510, -6343)), 2, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0298 : BasePool := (.node gPool5p64_pool64_part_0296
    gPool5p64_pool64_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0299 : BasePool := (.node gPool5p64_pool64_part_0295
    gPool5p64_pool64_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0300 : BasePool := (.node gPool5p64_pool64_part_0292
    gPool5p64_pool64_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0301 : BasePool := (.leaf ⟨((-6215, 1570, 1370),
    (1906, 6025, 1742), (-842, 2050, -6169)), 2, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0302 : BasePool := (.leaf ⟨((1751, 4790, -4118), (4618,
    1945, 4226), (4310, -4030, -2855)), 2, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0303 : BasePool := (.node gPool5p64_pool64_part_0301
    gPool5p64_pool64_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0304 : BasePool := (.leaf ⟨((-4681, 2858, -3590),
    (-4150, -4825, 1570), (-1958, 3394, 5255)), 2, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0305 : BasePool := (.leaf ⟨((5705, -2902, 1414), (790,
    4039, 5102), (-3130, -4270, 3865)), 2, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0306 : BasePool := (.node gPool5p64_pool64_part_0304
    gPool5p64_pool64_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0307 : BasePool := (.node gPool5p64_pool64_part_0303
    gPool5p64_pool64_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0308 : BasePool := (.leaf ⟨((695, -5230,
    -3890), (-3250, 3113, -4766), (5650, 2434, -2263)), 2, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0309 : BasePool := (.leaf ⟨((937, 530, 6466),
    (530, 6505, -610), (-6466, 610, 887)), 3, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0310 : BasePool := (.node gPool5p64_pool64_part_0308
    gPool5p64_pool64_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0311 : BasePool := (.leaf ⟨((4873, -4150, 1414),
    (1210, 3305, 5530), (-4214, -3850, 3223)), 3, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0312 : BasePool := (.leaf ⟨((-697, -5810, 2954), (910,
    2855, 5830), (-6454, 1030, 503)), 3, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0313 : BasePool := (.node gPool5p64_pool64_part_0311
    gPool5p64_pool64_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0314 : BasePool := (.node gPool5p64_pool64_part_0310
    gPool5p64_pool64_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0315 : BasePool := (.node gPool5p64_pool64_part_0307
    gPool5p64_pool64_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0316 : BasePool := (.node gPool5p64_pool64_part_0300
    gPool5p64_pool64_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0317 : BasePool := (.node gPool5p64_pool64_part_0285
    gPool5p64_pool64_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0318 : BasePool := (.leaf ⟨((-4583, 4670, 394), (1630,
    2105,
    -5990), (-4394, -4090, -2633)), 3, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0319 : BasePool := (.leaf ⟨((-6169, 2050, 842), (-1742,
    -6025, 1906), (1370, 1570, 6215)), 3, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0320 : BasePool := (.node gPool5p64_pool64_part_0318
    gPool5p64_pool64_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0321 : BasePool := (.leaf ⟨((-1049, 1790, -6218), (82,
    -6295, -1826), (-6470, -370, 985)), 3, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0322 : BasePool := (.leaf ⟨((55,
    6410, -1370), (-250, -1367, -6406), (-6550, 106, 233)), 3, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0323 : BasePool := (.node gPool5p64_pool64_part_0321
    gPool5p64_pool64_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0324 : BasePool := (.node gPool5p64_pool64_part_0320
    gPool5p64_pool64_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0325 : BasePool := (.leaf ⟨((-985, 1126, -6382), (-5830,
    2665, 1370), (2830, 5882, 601)), 3, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0326 : BasePool := (.leaf ⟨((-5335,
    1966, -3262), (770, 6055, 2390), (3730, 1562, -5159)), 3, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0327 : BasePool := (.node gPool5p64_pool64_part_0325
    gPool5p64_pool64_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0328 : BasePool := (.leaf ⟨((2935,
    5858, -194), (-3170, 1769, 5458), (4930, -2350, 3625)), 3, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0329 : BasePool := (.leaf ⟨((1129, 6410,
    -778), (-6278, 905, -1654), (-1510, 1030, 6295)), 4, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0330 : BasePool := (.node gPool5p64_pool64_part_0328
    gPool5p64_pool64_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0331 : BasePool := (.node gPool5p64_pool64_part_0327
    gPool5p64_pool64_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0332 : BasePool := (.node gPool5p64_pool64_part_0324
    gPool5p64_pool64_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0333 : BasePool := (.leaf ⟨((1799, 2170, -5918), (-3718,
    5335, 826), (5090, 3130, 2695)), 4, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0334 : BasePool := (.leaf ⟨((-121, -6350, -1622), (5522,
    775, -3446), (3530, -1430, 5335)), 4, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0335 : BasePool := (.node gPool5p64_pool64_part_0333
    gPool5p64_pool64_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0336 : BasePool := (.leaf ⟨((5161, -4030, 302), (2402,
    2665,
    -5486), (3250, 4430, 3575)), 4, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0337 : BasePool := (.leaf ⟨((-569,
    -6358, 1490), (-4250, -775, -4930), (4958, -1394, -4055)), 4, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0338 : BasePool := (.node gPool5p64_pool64_part_0336
    gPool5p64_pool64_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0339 : BasePool := (.node gPool5p64_pool64_part_0335
    gPool5p64_pool64_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0340 : BasePool := (.leaf ⟨((-1433, 5294, 3590), (-5794,
    -2633, 1570), (2710, -2830, 5255)), 4, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0341 : BasePool := (.leaf ⟨((-3305, 1850, -5350), (3670,
    5417, -394), (4310, -3194, -3767)), 4, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0342 : BasePool := (.node gPool5p64_pool64_part_0340
    gPool5p64_pool64_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0343 : BasePool := (.leaf ⟨((985, -4954, 4178), (-6070,
    775,
    2350), (-2270, -4222, -4471)), 4, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0344 : BasePool := (.leaf ⟨((-1015, 622, -6446), (6430,
    -679, -1078), (-770, -6490, -505)), 4, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0345 : BasePool := (.node gPool5p64_pool64_part_0343
    gPool5p64_pool64_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0346 : BasePool := (.node gPool5p64_pool64_part_0342
    gPool5p64_pool64_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0347 : BasePool := (.node gPool5p64_pool64_part_0339
    gPool5p64_pool64_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0348 : BasePool := (.node gPool5p64_pool64_part_0332
    gPool5p64_pool64_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0349 : BasePool := (.leaf ⟨((905, 4030, -5090), (-4510,
    4087, 2434), (4670, 3166,
    3337)), 4, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0350 : BasePool := (.leaf ⟨((3047, 4670, -3446), (1310,
    -4345, -4730), (-5654, 1510,
    -2953)), 2, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0351 : BasePool := (.node gPool5p64_pool64_part_0349
    gPool5p64_pool64_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0352 : BasePool := (.leaf ⟨((-1687, -1450, 6166), (2390,
    -6055, -770), (5866, 2050,
    2087)), 2, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0353 : BasePool := (.leaf ⟨((4825, -2378, 3746), (250,
    5671,
    3278), (-4430, -2270, 4265)),
    2, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0354 : BasePool := (.node gPool5p64_pool64_part_0352
    gPool5p64_pool64_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0355 : BasePool := (.node gPool5p64_pool64_part_0351
    gPool5p64_pool64_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0356 : BasePool := (.leaf ⟨((-3065, 5630, -1370), (1934,
    2455, 5762), (5462, 2290,
    -2809)), 3, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0357 : BasePool := (.leaf ⟨((3017, -5306, 2390), (4906,
    3767, 2170), (-3130, 790, 5705)),
    3, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0358 : BasePool := (.node gPool5p64_pool64_part_0356
    gPool5p64_pool64_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0359 : BasePool := (.leaf ⟨((-55, 4306, 4942), (4130,
    -3815,
    3370), (5090, 3142, -2681)),
    4, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0360 : BasePool := (.leaf ⟨((1225, -4138, 4934), (5450,
    -2009, -3038), (3430, 4670, 3065)), 4, 6,
    19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0361 : BasePool := (.node gPool5p64_pool64_part_0359
    gPool5p64_pool64_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0362 : BasePool := (.node gPool5p64_pool64_part_0358
    gPool5p64_pool64_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0363 : BasePool := (.node gPool5p64_pool64_part_0355
    gPool5p64_pool64_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0364 : BasePool := (.leaf ⟨((-1015, 4682, 4474), (-3370,
    -4249, 3682), (5530,
    -1730, 3065)), 2, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0365 : BasePool := (.leaf ⟨((2297, 1850, 5854), (5990,
    695,
    -2570), (-1346, 6250,
    -1447)), 2, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0366 : BasePool := (.node gPool5p64_pool64_part_0364
    gPool5p64_pool64_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0367 : BasePool := (.leaf ⟨((1895, 6190, -1030), (2098,
    -1639, -5990), (-5914,
    1402, -2455)), 3, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0368 : BasePool := (.leaf ⟨((5033, -2330, -3494), (3370,
    5495, 1190), (2506, -2710,
    5417)), 4, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0369 : BasePool := (.node gPool5p64_pool64_part_0367
    gPool5p64_pool64_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0370 : BasePool := (.node gPool5p64_pool64_part_0366
    gPool5p64_pool64_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0371 : BasePool := (.leaf ⟨((1289, -6250, 1498), (3898,
    1975, 4886),
    (-5110, -70, 4105)), 2, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0372 : BasePool := (.leaf ⟨((-3913, 2834, -4430), (-3934,
    2087, 4810), (3490,
    5530, 455)), 2, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0373 : BasePool := (.node gPool5p64_pool64_part_0371
    gPool5p64_pool64_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0374 : BasePool := (.leaf ⟨((1655, 1190, -6230), (-6230,
    1513, -1366), (1190,
    6266, 1513)), 2, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0375 : BasePool := (.leaf ⟨((-3305, -2534, -5062),
    (-4970,
    4105, 1190), (2710, 4438,
    -3991)), 2, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0376 : BasePool := (.node gPool5p64_pool64_part_0374
    gPool5p64_pool64_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0377 : BasePool := (.node gPool5p64_pool64_part_0373
    gPool5p64_pool64_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0378 : BasePool := (.node gPool5p64_pool64_part_0370
    gPool5p64_pool64_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0379 : BasePool := (.node gPool5p64_pool64_part_0363
    gPool5p64_pool64_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0380 : BasePool := (.node gPool5p64_pool64_part_0348
    gPool5p64_pool64_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0381 : BasePool := (.node gPool5p64_pool64_part_0317
    gPool5p64_pool64_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0382 : BasePool := (.leaf ⟨((-1655,
    -6230, 1190), (-6314, 1735, 302), (-602, -1070, -6439)), 2, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0383 : BasePool := (.leaf ⟨((1031, -1258,
    -6350), (-5210, 3655, -1570), (3842, 5294, -425)), 2, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0384 : BasePool := (.node gPool5p64_pool64_part_0382
    gPool5p64_pool64_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0385 : BasePool := (.leaf ⟨((6265,
    -1778, 746), (-1630, -3529, 5278), (-1030, -5230, -3815)), 2, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0386 : BasePool := (.leaf ⟨((-5353,
    1010, 3646), (530, 6455, -1010), (-3746, -530, -5353)), 2, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0387 : BasePool := (.node gPool5p64_pool64_part_0385
    gPool5p64_pool64_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0388 : BasePool := (.node gPool5p64_pool64_part_0384
    gPool5p64_pool64_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0389 : BasePool := (.leaf ⟨((-5801, -1282, 2770), (-2290,
    -2105, -5770), (2018, -6074, 1415)), 3, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0390 : BasePool := (.leaf ⟨((4055, -1394, 4958), (4930,
    -775, -4250), (1490, 6358, 569)), 3, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0391 : BasePool := (.node gPool5p64_pool64_part_0389
    gPool5p64_pool64_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0392 : BasePool := (.leaf ⟨((569, -5042, 4150), (-6050,
    -1975, -1570), (2458, -3694, -4825)), 4, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0393 : BasePool := (.leaf ⟨((-1111, -4702, 4430), (6110,
    695, 2270), (-2098, 4514, 4265)), 1, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0394 : BasePool := (.node gPool5p64_pool64_part_0392
    gPool5p64_pool64_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0395 : BasePool := (.node gPool5p64_pool64_part_0391
    gPool5p64_pool64_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0396 : BasePool := (.node gPool5p64_pool64_part_0388
    gPool5p64_pool64_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0397 : BasePool := (.leaf ⟨((2759, 2570, 5362), (4138,
    3415,
    -3766), (-4270, 4970, -185)), 2, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0398 : BasePool := (.leaf ⟨((1415, 2030, 6070), (-1246,
    6185, -1778), (-6278, -770, 1721)), 2, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0399 : BasePool := (.node gPool5p64_pool64_part_0397
    gPool5p64_pool64_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0400 : BasePool := (.leaf ⟨((649, -5990, 2582), (-6518,
    -695, 26), (250, -2570, -6025)), 2, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0401 : BasePool := (.leaf ⟨((-6407, 1210, 674), (-1030,
    -6295, 1510), (926, 1370, 6343)), 2, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0402 : BasePool := (.node gPool5p64_pool64_part_0400
    gPool5p64_pool64_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0403 : BasePool := (.node gPool5p64_pool64_part_0399
    gPool5p64_pool64_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0404 : BasePool := (.leaf ⟨((-55, -3730, -5390), (5950,
    2233, -1606), (2750, -4906, 3367)), 2, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0405 : BasePool := (.leaf ⟨((-5063, 3050, -2834), (4150,
    4055, -3050), (334, -4150, -5063)), 3, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0406 : BasePool := (.node gPool5p64_pool64_part_0404
    gPool5p64_pool64_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0407 : BasePool := (.leaf ⟨((3481, 3242, 4510), (4090,
    2105,
    -4670), (-3758, 5294, -905)), 3, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0408 : BasePool := (.leaf ⟨((-5735, 170, 3170), (-2186,
    4535, -4198), (-2302, -4730, -3911)), 4, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0409 : BasePool := (.node gPool5p64_pool64_part_0407
    gPool5p64_pool64_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0410 : BasePool := (.node gPool5p64_pool64_part_0406
    gPool5p64_pool64_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0411 : BasePool := (.node gPool5p64_pool64_part_0403
    gPool5p64_pool64_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0412 : BasePool := (.node gPool5p64_pool64_part_0396
    gPool5p64_pool64_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0413 : BasePool := (.leaf ⟨((-4265, 2270, 4430), (-3278,
    -5671, -250), (3746, -2378, 4825)),
    4, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0414 : BasePool := (.leaf ⟨((6295, -1510, -1030), (1370,
    6343, -926), (1210, 674, 6407)), 4, 5, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0415 : BasePool := (.node gPool5p64_pool64_part_0413
    gPool5p64_pool64_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0416 : BasePool := (.leaf ⟨((2057, 3974, 4790), (5126,
    -3943, 1070), (3530, 3410, -4345)), 1, 4, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0417 : BasePool := (.leaf ⟨((1415, -6070, -2030), (6278,
    1721, -770), (1246, -1778, 6185)), 2, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0418 : BasePool := (.node gPool5p64_pool64_part_0416
    gPool5p64_pool64_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0419 : BasePool := (.node gPool5p64_pool64_part_0415
    gPool5p64_pool64_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0420 : BasePool := (.leaf ⟨((-2455, 5210, 3130), (5770,
    937,
    2966), (1910, 3866, -4937)), 2, 5, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0421 : BasePool := (.leaf ⟨((-3017, -3130, -4906), (2390,
    -5705, 2170), (-5306, -790, 3767)), 4, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0422 : BasePool := (.node gPool5p64_pool64_part_0420
    gPool5p64_pool64_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0423 : BasePool := (.leaf ⟨((-505, 4510, 4730), (4510,
    -3193, 3526), (4730, 3526, -2857)), 3, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0424 : BasePool := (.leaf ⟨((4345, 4906, -142), (4730,
    -4135, 1870), (1310, -1342, -6281)), 2, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0425 : BasePool := (.node gPool5p64_pool64_part_0423
    gPool5p64_pool64_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0426 : BasePool := (.node gPool5p64_pool64_part_0422
    gPool5p64_pool64_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0427 : BasePool := (.node gPool5p64_pool64_part_0419
    gPool5p64_pool64_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0428 : BasePool := (.leaf ⟨((679, -6490, 622), (1078,
    -505,
    -6446), (6430, 770, 1015)), 3,
    2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0429 : BasePool := (.leaf ⟨((1559, -6362, -250), (4730,
    985,
    4430), (-4262, -1234, 4825)), 3, 4, 10,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0430 : BasePool := (.node gPool5p64_pool64_part_0428
    gPool5p64_pool64_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0431 : BasePool := (.leaf ⟨((4265, 4870, 1030), (-842,
    -631,
    6470), (4906, -4342, 215)), 4, 1, 20,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0432 : BasePool := (.leaf ⟨((6215, -1594, -1342), (1370,
    -55, 6410), (-1570, -6358, 281)), 1, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0433 : BasePool := (.node gPool5p64_pool64_part_0431
    gPool5p64_pool64_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0434 : BasePool := (.node gPool5p64_pool64_part_0430
    gPool5p64_pool64_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0435 : BasePool := (.leaf ⟨((-1465, -2578, 5846), (-5230,
    3929, 422), (-3670, -4570, -2935)), 1, 5,
    11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0436 : BasePool := (.leaf ⟨((-2105, 1630, -5990), (4670,
    4583, -394), (4090, -4394, -2633)), 1, 6, 7,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0437 : BasePool := (.node gPool5p64_pool64_part_0435
    gPool5p64_pool64_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0438 : BasePool := (.leaf ⟨((679, -6350, 1478), (1922,
    -1225, -6146), (6230, 1070, 1735)), 2, 3, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0439 : BasePool := (.leaf ⟨((1927, -4010, 4814), (4570,
    4345, 1790), (-4286, 2830, 4073)), 2, 3, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0440 : BasePool := (.node gPool5p64_pool64_part_0438
    gPool5p64_pool64_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0441 : BasePool := (.node gPool5p64_pool64_part_0437
    gPool5p64_pool64_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0442 : BasePool := (.node gPool5p64_pool64_part_0434
    gPool5p64_pool64_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0443 : BasePool := (.node gPool5p64_pool64_part_0427
    gPool5p64_pool64_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0444 : BasePool := (.node gPool5p64_pool64_part_0412
    gPool5p64_pool64_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0445 : BasePool := (.leaf ⟨((1975, 2374, -5782), (70,
    6055,
    2510),
    (6250, -818, 1799)), 2, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0446 : BasePool := (.leaf ⟨((4825, -4262, -1234), (250,
    -1559, 6362), (-4430,
    -4730, -985)), 2, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0447 : BasePool := (.node gPool5p64_pool64_part_0445
    gPool5p64_pool64_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0448 : BasePool := (.leaf ⟨((1801, 6218, 1030), (3110,
    55,
    -5770), (-5482,
    2074, -2935)), 3, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0449 : BasePool := (.leaf ⟨((-455, -3490, 5530), (5858,
    -2681, -1210), (2906, 4858,
    3305)), 3, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0450 : BasePool := (.node gPool5p64_pool64_part_0448
    gPool5p64_pool64_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0451 : BasePool := (.node gPool5p64_pool64_part_0447
    gPool5p64_pool64_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0452 : BasePool := (.leaf ⟨((-3305, 1730, -5390), (-5326,
    -3065, 2282),
    (-1918, 5530, 2951)), 3, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0453 : BasePool := (.leaf ⟨((-1289, -5110, 3898), (1498,
    -4105, -4886),
    (6250, -70, 1975)), 3, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0454 : BasePool := (.node gPool5p64_pool64_part_0452
    gPool5p64_pool64_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0455 : BasePool := (.leaf ⟨((1367, -3110, 5606), (-5770,
    -3095, -310),
    (2794, -4870, -3383)), 3, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0456 : BasePool := (.leaf ⟨((-5033, 2330, -3494), (-3370,
    -5495, 1190),
    (-2506, 2710, 5417)), 3, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0457 : BasePool := (.node gPool5p64_pool64_part_0455
    gPool5p64_pool64_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0458 : BasePool := (.node gPool5p64_pool64_part_0454
    gPool5p64_pool64_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0459 : BasePool := (.node gPool5p64_pool64_part_0451
    gPool5p64_pool64_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0460 : BasePool := (.leaf ⟨((-1511, 4970, -3998),
    (-6202, -185, 2114), (1490, 4270, 4745)), 3, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0461 : BasePool := (.leaf ⟨((1289, -2030, 6098), (6398,
    -185, -1414), (610, 6230, 1945)), 3, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0462 : BasePool := (.node gPool5p64_pool64_part_0460
    gPool5p64_pool64_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0463 : BasePool := (.leaf ⟨((1433, 2710, -5794), (-3590,
    5255, 1570), (5294, 2830, 2633)), 3, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0464 : BasePool := (.leaf ⟨((185, 6538, 434), (-6230, 41,
    2038),
    (2030, -470, 6215)), 3, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0465 : BasePool := (.node gPool5p64_pool64_part_0463
    gPool5p64_pool64_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0466 : BasePool := (.node gPool5p64_pool64_part_0462
    gPool5p64_pool64_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0467 : BasePool := (.leaf ⟨((-295, 4930, 4310), (-1010,
    -4297,
    4846), (6470, -446, 953)), 3, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0468 : BasePool := (.leaf ⟨((-55, -4130, 5090), (-5950,
    2167, 1694),
    (-2750, -4606, -3767)), 3, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0469 : BasePool := (.node gPool5p64_pool64_part_0467
    gPool5p64_pool64_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0470 : BasePool := (.leaf ⟨((3095, -4802, -3214), (-5410,
    -3689,
    302), (-2030, 2510, -5705)), 3, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0471 : BasePool := (.leaf ⟨((5815, -2830, 1070), (-3022,
    -5321,
    2350), (-146, -2578, -6025)), 4, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0472 : BasePool := (.node gPool5p64_pool64_part_0470
    gPool5p64_pool64_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0473 : BasePool := (.node gPool5p64_pool64_part_0469
    gPool5p64_pool64_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0474 : BasePool := (.node gPool5p64_pool64_part_0466
    gPool5p64_pool64_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0475 : BasePool := (.node gPool5p64_pool64_part_0459
    gPool5p64_pool64_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0476 : BasePool := (.leaf ⟨((-775,
    -4250, 4930), (-6358, -569, -1490), (1394, -4958, -4055)), 4, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0477 : BasePool := (.leaf ⟨((-313,
    2290, -6134), (6190, 2105, 470), (2134, -5770, -2263)), 4, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0478 : BasePool := (.node gPool5p64_pool64_part_0476
    gPool5p64_pool64_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0479 : BasePool := (.leaf ⟨((-775,
    6070, 2350), (2666, 2455, -5462), (-5938, 310, -2759)), 4, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0480 : BasePool := (.leaf ⟨((3943, 5210,
    -526), (-4310, 2855, -4030), (-2974, 2770, 5143)), 4, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0481 : BasePool := (.node gPool5p64_pool64_part_0479
    gPool5p64_pool64_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0482 : BasePool := (.node gPool5p64_pool64_part_0478
    gPool5p64_pool64_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0483 : BasePool := (.leaf ⟨((-215, 6470, -1030), (-3494,
    -985, -5458), (-5542, 370, 3481)), 4, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0484 : BasePool := (.leaf ⟨((3655, -4990, -2170), (-1870,
    1303, -6146), (5110, 4046, -697)), 4, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0485 : BasePool := (.node gPool5p64_pool64_part_0483
    gPool5p64_pool64_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0486 : BasePool := (.leaf ⟨((-185, -6202, 2114), (4970,
    -1511, -3998), (4270, 1490, 4745)), 4, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0487 : BasePool := (.leaf ⟨((-3655, 1570, -5210), (2690,
    5977, -86), (4730, -2186, -3977)), 4, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0488 : BasePool := (.node gPool5p64_pool64_part_0486
    gPool5p64_pool64_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0489 : BasePool := (.node gPool5p64_pool64_part_0485
    gPool5p64_pool64_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0490 : BasePool := (.node gPool5p64_pool64_part_0482
    gPool5p64_pool64_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0491 : BasePool := (.leaf ⟨((919, 6350, -1342), (-6158,
    425,
    -2206), (-2050, 1570, 6025)), 4, 3, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0492 : BasePool := (.leaf ⟨((4825, 250, -4430), (-2378,
    5671, -2270), (3746, 3278, 4265)), 1, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0493 : BasePool := (.node gPool5p64_pool64_part_0491
    gPool5p64_pool64_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0494 : BasePool := (.leaf ⟨((477, -5040, -4164), (3936,
    3555, -3852), (5220, -2220, 3285)), 0, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0495 : BasePool := (.leaf ⟨((743, -5410, 3626), (-4430,
    -3095, -3710), (4774, -2030, -4007)), 1, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0496 : BasePool := (.node gPool5p64_pool64_part_0494
    gPool5p64_pool64_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0497 : BasePool := (.node gPool5p64_pool64_part_0493
    gPool5p64_pool64_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0498 : BasePool := (.leaf ⟨((5959, 2710, 338), (2662,
    -5945,
    734), (610, -530, -6505)), 2, 3, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0499 : BasePool := (.leaf ⟨((4457, -2290, -4226), (-3470,
    2455, -4990), (3326, 5630, 457)), 2, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0500 : BasePool := (.node gPool5p64_pool64_part_0498
    gPool5p64_pool64_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0501 : BasePool := (.leaf ⟨((-3319, -1030, -5558),
    (-4858,
    3815, 2194), (2890, 5230, -2695)), 2, 3, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0502 : BasePool := (.leaf ⟨((-697, 5810, -2954), (-910,
    2855, 5830), (6454, 1030, 503)), 2, 3, 17,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0503 : BasePool := (.node gPool5p64_pool64_part_0501
    gPool5p64_pool64_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0504 : BasePool := (.node gPool5p64_pool64_part_0500
    gPool5p64_pool64_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0505 : BasePool := (.node gPool5p64_pool64_part_0497
    gPool5p64_pool64_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0506 : BasePool := (.node gPool5p64_pool64_part_0490
    gPool5p64_pool64_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0507 : BasePool := (.node gPool5p64_pool64_part_0475
    gPool5p64_pool64_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0508 : BasePool := (.node gPool5p64_pool64_part_0444
    gPool5p64_pool64_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0509 : BasePool := (.node gPool5p64_pool64_part_0381
    gPool5p64_pool64_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p64_pool64_part_0510 : BasePool := (.node gPool5p64_pool64_part_0254
    gPool5p64_pool64_part_0509)

/-- Generated certificate root. -/
noncomputable def pool64 : BasePool := gPool5p64_pool64_part_0510

theorem pool64_ok : poolValid 19 23 dirs19 dirs23 pool64 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
