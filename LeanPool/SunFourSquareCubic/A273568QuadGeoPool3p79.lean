/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p79 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool79` for the quad geo pool3p79 case. -/
noncomputable abbrev gPool3p79_pool79_part_0000 : BasePool := (.leaf ⟨((769, -3142, 6650), (-1190,
    6545, 3230), (-7258, -1406, 175)), 4, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0001 : BasePool := (.leaf ⟨((-3103, 754, 6670), (-5746,
    -4097,
    -2210), (3470, -6110, 2305)), 4, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0002 : BasePool := (.node gPool3p79_pool79_part_0000
    gPool3p79_pool79_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0003 : BasePool := (.leaf ⟨((1105, 6530, 3290), (5950,
    -2737,
    3434), (4250, 2134, -5663)), 4, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0004 : BasePool := (.leaf ⟨((2465, 6862, 1234), (4930,
    -2641, 4838),
    (4930, -790, -5455)), 4, 6, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0005 : BasePool := (.node gPool3p79_pool79_part_0003
    gPool3p79_pool79_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0006 : BasePool := (.node gPool3p79_pool79_part_0002
    gPool3p79_pool79_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0007 : BasePool := (.leaf ⟨((4223, 5570, -2414), (-1010,
    -2255, -6970), (-5986, 4310, -527)), 2, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0008 : BasePool := (.leaf ⟨((-6721, -2422, -1910),
    (-2890,
    6545, 1870), (1078, 2446, -6895)), 2, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0009 : BasePool := (.node gPool3p79_pool79_part_0007
    gPool3p79_pool79_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0010 : BasePool := (.leaf ⟨((463, 4250, -6034), (7190,
    1105, 1330), (1666, -5950, -4063)), 4, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0011 : BasePool := (.leaf ⟨((-5887, 1870, 4066), (-290,
    6545,
    -3430), (-4466, -2890, -5137)), 4, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0012 : BasePool := (.node gPool3p79_pool79_part_0010
    gPool3p79_pool79_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0013 : BasePool := (.node gPool3p79_pool79_part_0009
    gPool3p79_pool79_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0014 : BasePool := (.node gPool3p79_pool79_part_0006
    gPool3p79_pool79_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0015 : BasePool := (.leaf ⟨((-6305, 134,
    -3862), (-1430, 6785, 2570), (3590, 2938, -5759)), 4, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0016 : BasePool := (.leaf ⟨((-6545, 2890,
    1870), (1670, -847, 7154), (3010, 6754, 97)), 1, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0017 : BasePool := (.node gPool3p79_pool79_part_0015
    gPool3p79_pool79_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0018 : BasePool := (.leaf ⟨((545, 6890, 2630),
    (-6970, 1343, -2074), (-2410, -2326, 6593)), 1, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0019 : BasePool := (.leaf ⟨((-2815, 2030, 6530),
    (6398, -1711, 3290), (2414, 6902, -1105)), 1, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0020 : BasePool := (.node gPool3p79_pool79_part_0018
    gPool3p79_pool79_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0021 : BasePool := (.node gPool3p79_pool79_part_0017
    gPool3p79_pool79_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0022 : BasePool := (.leaf ⟨((-1247, 754,
    -7250), (6946, 2353, -950), (2210, -6970, -1105)), 1, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0023 : BasePool := (.leaf ⟨((2575, 5230, -4550),
    (5746, 1105, 4522), (3878, -5110, -3679)), 1, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0024 : BasePool := (.node gPool3p79_pool79_part_0022
    gPool3p79_pool79_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0025 : BasePool := (.leaf ⟨((7295, 230, 1190),
    (-1190, 2737, 6766), (-230, -6866, 2737)), 1, 5, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0026 : BasePool := (.leaf ⟨((-2191, 6962, -1190), (6910,
    1855, -1870), (-1462, -1666, -7055)), 2, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0027 : BasePool := (.node gPool3p79_pool79_part_0025
    gPool3p79_pool79_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0028 : BasePool := (.node gPool3p79_pool79_part_0024
    gPool3p79_pool79_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0029 : BasePool := (.node gPool3p79_pool79_part_0021
    gPool3p79_pool79_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0030 : BasePool := (.node gPool3p79_pool79_part_0014
    gPool3p79_pool79_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0031 : BasePool := (.leaf ⟨((1153, 5746, -4510), (4654,
    -4097, -4030), (-5630, -2210, -4255)), 2, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0032 : BasePool := (.leaf ⟨((1855, 2338, -6766), (-6110,
    4159, -238), (3730, 5650, 2975)), 2, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0033 : BasePool := (.node gPool3p79_pool79_part_0031
    gPool3p79_pool79_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0034 : BasePool := (.leaf ⟨((-1105, 170, -7310), (-950,
    7327, 314), (7250, 986, -1073)), 2, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0035 : BasePool := (.leaf ⟨((1153,
    -5746, 4510), (-4654, -4097, -4030), (5630, -2210, -4255)), 3, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0036 : BasePool := (.node gPool3p79_pool79_part_0034
    gPool3p79_pool79_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0037 : BasePool := (.node gPool3p79_pool79_part_0033
    gPool3p79_pool79_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0038 : BasePool := (.leaf ⟨((-1727, -3886, -6050),
    (-2686,
    -5423, 4250), (-6670, 3190, -145)), 3, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0039 : BasePool := (.leaf ⟨((-1105, -170, -7310), (950,
    7327, -314), (7250, -986, -1073)), 4, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0040 : BasePool := (.node gPool3p79_pool79_part_0038
    gPool3p79_pool79_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0041 : BasePool := (.leaf ⟨((6385, 3730, -70), (-2738,
    4591,
    -5110), (-2534, 4438, 5345)), 2, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0042 : BasePool := (.leaf ⟨((-3953, -5846, 2210), (6154,
    -4097, 170), (1090, 1930, 7055)), 2, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0043 : BasePool := (.node gPool3p79_pool79_part_0041
    gPool3p79_pool79_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0044 : BasePool := (.node gPool3p79_pool79_part_0040
    gPool3p79_pool79_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0045 : BasePool := (.node gPool3p79_pool79_part_0037
    gPool3p79_pool79_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0046 : BasePool := (.leaf ⟨((-5355, 4500, 2400), (3060,
    51,
    6732), (4080, 5868, -1899)), 0, 6, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0047 : BasePool := (.leaf ⟨((-6847, 2690, -754), (1150,
    895,
    -7250), (-2546, -6830, -1247)), 1, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0048 : BasePool := (.node gPool3p79_pool79_part_0046
    gPool3p79_pool79_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0049 : BasePool := (.leaf ⟨((7055, -2210, -170), (2158,
    6719, 2210), (-506, -2158, 7055)), 4, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0050 : BasePool := (.leaf ⟨((3569, 670, 6442), (-2942,
    -6385, 2294), (5770, -3670, -2815)), 4, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0051 : BasePool := (.node gPool3p79_pool79_part_0049
    gPool3p79_pool79_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0052 : BasePool := (.node gPool3p79_pool79_part_0048
    gPool3p79_pool79_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0053 : BasePool := (.leaf ⟨((4625, -3422, -4646), (-2350,
    4321, -5522), (5270, 4930, 1615)), 4, 5,
    5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0054 : BasePool := (.leaf ⟨((1121, -7090, -1778), (7022,
    545, 2254), (-2030, -2030, 6815)), 2, 3, 11,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0055 : BasePool := (.node gPool3p79_pool79_part_0053
    gPool3p79_pool79_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0056 : BasePool := (.leaf ⟨((-1423, -314, -7250), (6886,
    2273, -1450), (2290, -7030, -145)), 4, 1,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0057 : BasePool := (.leaf ⟨((1199, -5650, -4618), (7282,
    625, 1126), (-470, -4730, 5665)), 1, 2, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0058 : BasePool := (.node gPool3p79_pool79_part_0056
    gPool3p79_pool79_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0059 : BasePool := (.node gPool3p79_pool79_part_0055
    gPool3p79_pool79_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0060 : BasePool := (.node gPool3p79_pool79_part_0052
    gPool3p79_pool79_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0061 : BasePool := (.node gPool3p79_pool79_part_0045
    gPool3p79_pool79_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0062 : BasePool := (.node gPool3p79_pool79_part_0030
    gPool3p79_pool79_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0063 : BasePool := (.leaf ⟨((4705, 1870, -5390), (286,
    -7055, -2198),
    (-5698, 1190, -4561)), 1, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0064 : BasePool := (.leaf ⟨((-3551, -3782, -5270), (5270,
    -5185, 170),
    (-3782, -3674, 5185)), 1, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0065 : BasePool := (.node gPool3p79_pool79_part_0063
    gPool3p79_pool79_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0066 : BasePool := (.leaf ⟨((-5759, -2938, 3590), (2570,
    -6785,
    -1430), (3862, 134, 6305)), 4, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0067 : BasePool := (.leaf ⟨((-5777, -4486, -1090),
    (-4586,
    5777, 530),
    (530, 1090, -7295)), 4, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0068 : BasePool := (.node gPool3p79_pool79_part_0066
    gPool3p79_pool79_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0069 : BasePool := (.node gPool3p79_pool79_part_0065
    gPool3p79_pool79_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0070 : BasePool := (.leaf ⟨((6257, -3926, -350), (-1274,
    -1393, -7150), (3730, 6110, -1855)), 4, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0071 : BasePool := (.leaf ⟨((-1199, 7282, 470), (-5650,
    -625,
    -4730), (-4618, -1126, 5665)), 2, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0072 : BasePool := (.node gPool3p79_pool79_part_0070
    gPool3p79_pool79_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0073 : BasePool := (.leaf ⟨((-2767, 1094, 6770), (6694,
    2017, 2410), (-1490, 7030, -1745)), 1, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0074 : BasePool := (.leaf ⟨((1343, -4426, -5770), (-2074,
    -5857, 4010), (-6970, 890, -2305)), 1, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0075 : BasePool := (.node gPool3p79_pool79_part_0073
    gPool3p79_pool79_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0076 : BasePool := (.node gPool3p79_pool79_part_0072
    gPool3p79_pool79_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0077 : BasePool := (.node gPool3p79_pool79_part_0069
    gPool3p79_pool79_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0078 : BasePool := (.leaf ⟨((-1457,
    -7250, -26), (590, -145, 7370), (-7226, 1450, 607)), 1, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0079 : BasePool := (.leaf ⟨((-7391, -50, 238),
    (238, -2975, 6766), (50, 6770, 2975)), 1, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0080 : BasePool := (.node gPool3p79_pool79_part_0078
    gPool3p79_pool79_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0081 : BasePool := (.leaf ⟨((3631, -50, 6442),
    (5042, 4625, -2806), (-4010, 5770, 2305)), 1, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0082 : BasePool := (.leaf ⟨((6305, -3298, -2014), (2210,
    6239, -3298), (3170, 2210, 6305)), 1, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0083 : BasePool := (.node gPool3p79_pool79_part_0081
    gPool3p79_pool79_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0084 : BasePool := (.node gPool3p79_pool79_part_0080
    gPool3p79_pool79_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0085 : BasePool := (.leaf ⟨((-2273, -314,
    -7030), (-6886, -1423, 2290), (-1450, 7250, 145)), 2, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0086 : BasePool := (.leaf ⟨((65, 4094, -6158),
    (-3470, 5455, 3590), (6530, 2858, 1969)), 2, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0087 : BasePool := (.node gPool3p79_pool79_part_0085
    gPool3p79_pool79_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0088 : BasePool := (.leaf ⟨((-1247, -3190,
    -6554), (-5770, 4495, -1090), (4454, 4930, -3247)), 3, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0089 : BasePool := (.leaf ⟨((2639, 3298, 6070),
    (290, -6545, 3430), (6902, -986, -2465)), 4, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0090 : BasePool := (.node gPool3p79_pool79_part_0088
    gPool3p79_pool79_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0091 : BasePool := (.node gPool3p79_pool79_part_0087
    gPool3p79_pool79_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0092 : BasePool := (.node gPool3p79_pool79_part_0084
    gPool3p79_pool79_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0093 : BasePool := (.node gPool3p79_pool79_part_0077
    gPool3p79_pool79_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0094 : BasePool := (.leaf ⟨((-911, 7198, 1430), (2210,
    -1105, 6970), (6998, 1286, -2015)), 2, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0095 : BasePool := (.leaf ⟨((-97,
    -1870, 7154), (-3010, 6545, 1670), (-6754, -2890, -847)), 1, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0096 : BasePool := (.node gPool3p79_pool79_part_0094
    gPool3p79_pool79_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0097 : BasePool := (.leaf ⟨((7247, 230, -1454), (-1450,
    -145, -7250), (-254, 7390, -97)), 2, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0098 : BasePool := (.leaf ⟨((1297,
    -3170, -6554), (5150, 5105, -1450), (5146, -4310, 3103)), 1, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0099 : BasePool := (.node gPool3p79_pool79_part_0097
    gPool3p79_pool79_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0100 : BasePool := (.node gPool3p79_pool79_part_0096
    gPool3p79_pool79_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0101 : BasePool := (.leaf ⟨((1727, 5914, 4090), (86,
    -4223,
    6070), (7190, -1370, -1055)), 4, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0102 : BasePool := (.leaf ⟨((2095,
    3890, 5930), (1822, -6271, 3470), (6854, 478, -2735)), 4, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0103 : BasePool := (.node gPool3p79_pool79_part_0101
    gPool3p79_pool79_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0104 : BasePool := (.leaf ⟨((-2095,
    -6022, -3746), (4790, 1679, -5378), (5230, -3950, 3425)), 2, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0105 : BasePool := (.leaf ⟨((6767, 1406,
    -2630), (-2606, -383, -6910), (-1450, 7250, 145)), 2, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0106 : BasePool := (.node gPool3p79_pool79_part_0104
    gPool3p79_pool79_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0107 : BasePool := (.node gPool3p79_pool79_part_0103
    gPool3p79_pool79_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0108 : BasePool := (.node gPool3p79_pool79_part_0100
    gPool3p79_pool79_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0109 : BasePool := (.leaf ⟨((-5441, -2630, 4262), (-1462,
    -5185, -5066), (4790, -4570, 3295)), 2, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0110 : BasePool := (.leaf ⟨((-145, 2630, 6910), (-7366,
    545,
    -362), (-638, -6890, 2609)), 2, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0111 : BasePool := (.node gPool3p79_pool79_part_0109
    gPool3p79_pool79_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0112 : BasePool := (.leaf ⟨((6145, -3950, -1150), (-2210,
    -4913, 5066), (-3470, -3866, -5263)), 2, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0113 : BasePool := (.leaf ⟨((-4255, -3178, 5146), (-1190,
    -5729, -4522), (5930, -3430, 2785)), 2, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0114 : BasePool := (.node gPool3p79_pool79_part_0112
    gPool3p79_pool79_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0115 : BasePool := (.node gPool3p79_pool79_part_0111
    gPool3p79_pool79_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0116 : BasePool := (.leaf ⟨((5825, -3778, -2546), (3950,
    2129, 5878), (-2270, -5990, 3695)), 2, 6,
    6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0117 : BasePool := (.leaf ⟨((1265, 4030, -6070), (2,
    -6161,
    -4090), (-7286, 698, -1055)), 3, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0118 : BasePool := (.node gPool3p79_pool79_part_0116
    gPool3p79_pool79_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0119 : BasePool := (.leaf ⟨((-4655, -22, 5746), (-5590,
    1729, -4522), (-1330, -7190, -1105)), 3, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0120 : BasePool := (.leaf ⟨((-5185, -638, 5234), (1870,
    6641, 2662), (-4930, 3190, -4495)), 3, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0121 : BasePool := (.node gPool3p79_pool79_part_0119
    gPool3p79_pool79_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0122 : BasePool := (.node gPool3p79_pool79_part_0118
    gPool3p79_pool79_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0123 : BasePool := (.node gPool3p79_pool79_part_0115
    gPool3p79_pool79_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0124 : BasePool := (.node gPool3p79_pool79_part_0108
    gPool3p79_pool79_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0125 : BasePool := (.node gPool3p79_pool79_part_0093
    gPool3p79_pool79_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0126 : BasePool := (.node gPool3p79_pool79_part_0062
    gPool3p79_pool79_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0127 : BasePool := (.leaf ⟨((5105, -4538, 2834), (4310,
    5809, 1538),
    (-3170, 590, 6655)), 3, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0128 : BasePool := (.leaf ⟨((799, -4130, -6082), (-4318,
    -5215, 2974), (-5950,
    3230, -2975)), 2, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0129 : BasePool := (.node gPool3p79_pool79_part_0127
    gPool3p79_pool79_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0130 : BasePool := (.leaf ⟨((1135, -4730, 5570), (2182,
    5599, 4310),
    (-6974, 982, 2255)), 2, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0131 : BasePool := (.leaf ⟨((5345, -4130, -3010), (-3934,
    -545, -6238),
    (3262, 6110, -2591)), 3, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0132 : BasePool := (.node gPool3p79_pool79_part_0130
    gPool3p79_pool79_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0133 : BasePool := (.node gPool3p79_pool79_part_0129
    gPool3p79_pool79_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0134 : BasePool := (.leaf ⟨((-3295, 5510, 3670), (5878,
    4321,
    -1210), (-3046, 2378, -6305)), 2, 4, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0135 : BasePool := (.leaf ⟨((4879, 3230, 4522), (-722,
    6335,
    -3746),
    (-5510, 2030, 4495)), 3, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0136 : BasePool := (.node gPool3p79_pool79_part_0134
    gPool3p79_pool79_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0137 : BasePool := (.leaf ⟨((5903, 50, 4454), (-3250,
    5105,
    4250),
    (-3046, -5350, 4097)), 1, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0138 : BasePool := (.leaf ⟨((-6655, 1430, -2890), (3194,
    2015, -6358),
    (-442, -6970, -2431)), 1, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0139 : BasePool := (.node gPool3p79_pool79_part_0137
    gPool3p79_pool79_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0140 : BasePool := (.node gPool3p79_pool79_part_0136
    gPool3p79_pool79_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0141 : BasePool := (.node gPool3p79_pool79_part_0133
    gPool3p79_pool79_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0142 : BasePool := (.leaf ⟨((-4159, -3430, -5062),
    (-3562, 6335, -1366), (4970, 1670, -5215)), 1, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0143 : BasePool := (.leaf ⟨((2111, 1610, -6902), (6202,
    -3905, 986), (-3430, -6070, -2465)), 2, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0144 : BasePool := (.node gPool3p79_pool79_part_0142
    gPool3p79_pool79_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0145 : BasePool := (.leaf ⟨((-2641, -790, 6862), (4838,
    -5455, 1234), (4930, 4930, 2465)), 2, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0146 : BasePool := (.leaf ⟨((4607, 5774, -350), (-5474,
    4207,
    -2650), (-1870, 1910, 6895)), 2, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0147 : BasePool := (.node gPool3p79_pool79_part_0145
    gPool3p79_pool79_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0148 : BasePool := (.node gPool3p79_pool79_part_0144
    gPool3p79_pool79_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0149 : BasePool := (.leaf ⟨((-1055, 4930, -5410),
    (-370, 5423, 5014), (7310, 986, -527)), 2, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0150 : BasePool := (.leaf ⟨((1135, 142, -7306), (5570,
    4769,
    958), (4730, -5650, 625)), 2, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0151 : BasePool := (.node gPool3p79_pool79_part_0149
    gPool3p79_pool79_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0152 : BasePool := (.leaf ⟨((3631, 50, 6442), (-5042,
    4625,
    2806), (-4010, -5770, 2305)), 3, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0153 : BasePool := (.leaf ⟨((-4975, -638, -5434), (-2750,
    6641,
    1738), (4730, 3190, -4705)), 3, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0154 : BasePool := (.node gPool3p79_pool79_part_0152
    gPool3p79_pool79_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0155 : BasePool := (.node gPool3p79_pool79_part_0151
    gPool3p79_pool79_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0156 : BasePool := (.node gPool3p79_pool79_part_0148
    gPool3p79_pool79_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0157 : BasePool := (.node gPool3p79_pool79_part_0141
    gPool3p79_pool79_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0158 : BasePool := (.leaf ⟨((-2095,
    -5570, -4390), (6670, -3103, 754), (-2410, -3746, 5903)), 3, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0159 : BasePool := (.leaf ⟨((625, 394,
    -7358), (5270, -5185, 170), (-5150, -5258, -719)), 1, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0160 : BasePool := (.node gPool3p79_pool79_part_0158
    gPool3p79_pool79_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0161 : BasePool := (.leaf ⟨((4879, -722,
    -5510), (-3230, -6335, -2030), (-4522, 3746, -4495)), 1, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0162 : BasePool := (.leaf ⟨((6511, -1190,
    -3298), (1498, -5345, 4886), (-3170, -4970, -4465)), 2, 3, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0163 : BasePool := (.node gPool3p79_pool79_part_0161
    gPool3p79_pool79_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0164 : BasePool := (.node gPool3p79_pool79_part_0160
    gPool3p79_pool79_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0165 : BasePool := (.leaf ⟨((-2095, -5230, -4790), (6830,
    -2833, 106), (-1910, -4394, 5633)), 2, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0166 : BasePool := (.leaf ⟨((7265, 1094, 842), (-170,
    5185,
    -5270), (-1370, 5158, 5119)), 1, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0167 : BasePool := (.node gPool3p79_pool79_part_0165
    gPool3p79_pool79_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0168 : BasePool := (.leaf ⟨((4207, -5774, 1910), (-5474,
    -4607, -1870), (2650, -350, -6895)), 2, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0169 : BasePool := (.leaf ⟨((-5425, -274, -5018), (4270,
    -4145, -4390), (-2650, -6118, 3199)), 2, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0170 : BasePool := (.node gPool3p79_pool79_part_0168
    gPool3p79_pool79_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0171 : BasePool := (.node gPool3p79_pool79_part_0167
    gPool3p79_pool79_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0172 : BasePool := (.node gPool3p79_pool79_part_0164
    gPool3p79_pool79_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0173 : BasePool := (.leaf ⟨((-5903, -3250, 3046), (50,
    -5105, -5350), (4454, -4250, 4097)), 3, 2,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0174 : BasePool := (.leaf ⟨((7327, -790, -614), (170,
    5455,
    -4990), (986, 4930, 5423)), 3, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0175 : BasePool := (.node gPool3p79_pool79_part_0173
    gPool3p79_pool79_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0176 : BasePool := (.leaf ⟨((6145, -4114, 2), (-3470,
    -5185,
    -3970), (2210, 3298, -6239)), 4, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0177 : BasePool := (.leaf ⟨((5615, 314, -4802), (2470,
    6145,
    3290), (4130, -4102, 4561)), 2, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0178 : BasePool := (.node gPool3p79_pool79_part_0176
    gPool3p79_pool79_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0179 : BasePool := (.node gPool3p79_pool79_part_0175
    gPool3p79_pool79_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0180 : BasePool := (.leaf ⟨((-5185, 5182, -974), (4930,
    5249, 1682), (1870, 530, -7135)), 4, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0181 : BasePool := (.leaf ⟨((4895, -526, -5518), (4370,
    4895, 3410), (3410, -5518, 3551)), 1, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0182 : BasePool := (.node gPool3p79_pool79_part_0180
    gPool3p79_pool79_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0183 : BasePool := (.leaf ⟨((4495, 3190, -4930), (-5098,
    -961, -5270), (-2914, 6602, 1615)), 2, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0184 : BasePool := (.leaf ⟨((-4975, -5434, -638), (4730,
    -4705, 3190), (-2750, 1738, 6641)), 2, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0185 : BasePool := (.node gPool3p79_pool79_part_0183
    gPool3p79_pool79_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0186 : BasePool := (.node gPool3p79_pool79_part_0182
    gPool3p79_pool79_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0187 : BasePool := (.node gPool3p79_pool79_part_0179
    gPool3p79_pool79_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0188 : BasePool := (.node gPool3p79_pool79_part_0172
    gPool3p79_pool79_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0189 : BasePool := (.node gPool3p79_pool79_part_0157
    gPool3p79_pool79_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0190 : BasePool := (.leaf ⟨((-1105, -7190, 1330), (4522,
    -1729, -5590), (5746, -22,
    4655)), 4, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0191 : BasePool := (.leaf ⟨((2465, 5626, -4118), (-6970,
    2095, -1310), (170, 4318, 6001)),
    4, 6, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0192 : BasePool := (.node gPool3p79_pool79_part_0190
    gPool3p79_pool79_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0193 : BasePool := (.leaf ⟨((-4495, 5390, 2330), (-5858,
    -4319, -1310), (406, -2642,
    6895)), 1, 1, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0194 : BasePool := (.leaf ⟨((-2975, -1270, -6650),
    (-6154,
    3535, 2078), (2822, 6370,
    -2479)), 3, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0195 : BasePool := (.node gPool3p79_pool79_part_0193
    gPool3p79_pool79_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0196 : BasePool := (.node gPool3p79_pool79_part_0192
    gPool3p79_pool79_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0197 : BasePool := (.leaf ⟨((-7327, -170, -986), (950,
    1105,
    -7250), (314,
    -7310, -1073)), 4, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0198 : BasePool := (.leaf ⟨((2609, -890, 6862), (6662,
    2305,
    -2234), (-1870, 6970,
    1615)), 4, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0199 : BasePool := (.node gPool3p79_pool79_part_0197
    gPool3p79_pool79_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0200 : BasePool := (.leaf ⟨((-7327, 170, 986), (-790,
    -5455,
    -4930), (614, -4990,
    5423)), 1, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0201 : BasePool := (.leaf ⟨((6385, -1286, 3502), (-1370,
    -7265, -170), (3470, -502, -6511)),
    1, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0202 : BasePool := (.node gPool3p79_pool79_part_0200
    gPool3p79_pool79_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0203 : BasePool := (.node gPool3p79_pool79_part_0199
    gPool3p79_pool79_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0204 : BasePool := (.node gPool3p79_pool79_part_0196
    gPool3p79_pool79_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0205 : BasePool := (.leaf ⟨((6719, 2870, -1142), (-2842,
    6815, 406), (1210,
    70, 7295)), 2, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0206 : BasePool := (.leaf ⟨((2975, -6230, -2650), (986,
    -2465, 6902), (-6698, -3130,
    -161)), 3, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0207 : BasePool := (.node gPool3p79_pool79_part_0205
    gPool3p79_pool79_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0208 : BasePool := (.leaf ⟨((-3505, 6082, -2326), (-5710,
    -1601, 4418), (3130,
    3890, 5455)), 3, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0209 : BasePool := (.leaf ⟨((-895, -670, 7310), (926,
    7295,
    782), (-7282, 1010,
    -799)), 1, 3, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0210 : BasePool := (.node gPool3p79_pool79_part_0208
    gPool3p79_pool79_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0211 : BasePool := (.node gPool3p79_pool79_part_0207
    gPool3p79_pool79_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0212 : BasePool := (.leaf ⟨((2927, 5714, -3670), (4814,
    1073, 5510), (4790,
    -4570, -3295)), 1, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0213 : BasePool := (.leaf ⟨((-5599, 3850, 2918), (-4682,
    -5425, -1826), (1190,
    -3230, 6545)), 3, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0214 : BasePool := (.node gPool3p79_pool79_part_0212
    gPool3p79_pool79_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0215 : BasePool := (.leaf ⟨((2543, -6250, -3026), (5510,
    -145, 4930),
    (-4226, -3950, 4607)), 2, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0216 : BasePool := (.leaf ⟨((6511, -3470, -502), (-3502,
    -6385, -1286),
    (170, 1370, -7265)), 2, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0217 : BasePool := (.node gPool3p79_pool79_part_0215
    gPool3p79_pool79_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0218 : BasePool := (.node gPool3p79_pool79_part_0214
    gPool3p79_pool79_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0219 : BasePool := (.node gPool3p79_pool79_part_0211
    gPool3p79_pool79_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0220 : BasePool := (.node gPool3p79_pool79_part_0204
    gPool3p79_pool79_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0221 : BasePool := (.leaf ⟨((383, -2606,
    -6910), (1406, -6767, 2630), (-7250, -1450, 145)), 3, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0222 : BasePool := (.leaf ⟨((833, 5390, -4994),
    (1870, 4705, 5390), (7106, -1870, -833)), 2, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0223 : BasePool := (.node gPool3p79_pool79_part_0221
    gPool3p79_pool79_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0224 : BasePool := (.leaf ⟨((-6607, 926, -3190),
    (-3026, -4607, 4930), (-1370, 5710, 4495)), 1, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0225 : BasePool := (.leaf ⟨((-6335, -1742, 3394),
    (-2030, -4031, -5858), (3230, -5950, 2975)), 1, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0226 : BasePool := (.node gPool3p79_pool79_part_0224
    gPool3p79_pool79_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0227 : BasePool := (.node gPool3p79_pool79_part_0223
    gPool3p79_pool79_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0228 : BasePool := (.leaf ⟨((7105,
    -1610, -1270), (1798, 2689, 6650), (-986, -6698, 2975)), 2, 1, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0229 : BasePool := (.leaf ⟨((5455, 622,
    -4954), (-4990, 929, -5378), (170, 7310, 1105)), 2, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0230 : BasePool := (.node gPool3p79_pool79_part_0228
    gPool3p79_pool79_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0231 : BasePool := (.leaf ⟨((-1073, 670,
    -7286), (-7250, 895, 1150), (986, 7310, 527)), 1, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0232 : BasePool := (.leaf ⟨((-5999, -3818, 2030),
    (230, 3185, 6670), (-4318, 5474, -2465)), 2, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0233 : BasePool := (.node gPool3p79_pool79_part_0231
    gPool3p79_pool79_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0234 : BasePool := (.node gPool3p79_pool79_part_0230
    gPool3p79_pool79_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0235 : BasePool := (.node gPool3p79_pool79_part_0227
    gPool3p79_pool79_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0236 : BasePool := (.leaf ⟨((3505,
    5710, -3130), (-530, 3793, 6326), (6490, -2774, 2207)), 2, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0237 : BasePool := (.leaf ⟨((-2095, -2570,
    6610), (694, 6785, 2858), (-7058, 1430, -1681)), 4, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0238 : BasePool := (.node gPool3p79_pool79_part_0236
    gPool3p79_pool79_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0239 : BasePool := (.leaf ⟨((5185, 1870,
    4930), (4846, -4415, -3422), (2078, 5630, -4321)), 1, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0240 : BasePool := (.leaf ⟨((4417, -5930, 106),
    (-2650, -1855, 6650), (-5306, -4010, -3233)), 1, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0241 : BasePool := (.node gPool3p79_pool79_part_0239
    gPool3p79_pool79_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0242 : BasePool := (.node gPool3p79_pool79_part_0238
    gPool3p79_pool79_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0243 : BasePool := (.leaf ⟨((4321,
    -5630, -2078), (3422, 4415, -4846), (4930, 1870, 5185)), 1, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0244 : BasePool := (.leaf ⟨((-6257,
    -1274, 3730), (-3926, 1393, -6110), (350, -7150, -1855)), 1, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0245 : BasePool := (.node gPool3p79_pool79_part_0243
    gPool3p79_pool79_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0246 : BasePool := (.leaf ⟨((-2975, 50, -6770), (6562,
    1841,
    -2870), (1666, -7162, -785)), 3, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0247 : BasePool := (.leaf ⟨((5329, -4990, -1178), (5122,
    5105, 1546), (-230, -1930, 7135)), 3, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0248 : BasePool := (.node gPool3p79_pool79_part_0246
    gPool3p79_pool79_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0249 : BasePool := (.node gPool3p79_pool79_part_0245
    gPool3p79_pool79_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0250 : BasePool := (.node gPool3p79_pool79_part_0242
    gPool3p79_pool79_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0251 : BasePool := (.node gPool3p79_pool79_part_0235
    gPool3p79_pool79_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0252 : BasePool := (.node gPool3p79_pool79_part_0220
    gPool3p79_pool79_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0253 : BasePool := (.node gPool3p79_pool79_part_0189
    gPool3p79_pool79_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0254 : BasePool := (.node gPool3p79_pool79_part_0126
    gPool3p79_pool79_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0255 : BasePool := (.leaf ⟨((-5759, 2570, 3862), (-2938,
    -6785, 134),
    (3590, -1430, 6305)), 3, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0256 : BasePool := (.leaf ⟨((5857, -4426, -890), (2074,
    1343, 6970), (-4010,
    -5770, 2305)), 3, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0257 : BasePool := (.node gPool3p79_pool79_part_0255
    gPool3p79_pool79_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0258 : BasePool := (.leaf ⟨((5423, -4814, -1450), (4114,
    3023, 5350),
    (-2890, -4730, 4895)), 3, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0259 : BasePool := (.leaf ⟨((3857, -5726, 2650), (3074,
    -1007, -6650),
    (5510, 4570, 1855)), 4, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0260 : BasePool := (.node gPool3p79_pool79_part_0258
    gPool3p79_pool79_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0261 : BasePool := (.node gPool3p79_pool79_part_0257
    gPool3p79_pool79_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0262 : BasePool := (.leaf ⟨((-6545, -1870, -2890),
    (-3010,
    97, 6754), (-1670, 7154, -847)), 4, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0263 : BasePool := (.leaf ⟨((6145, 3290, -2470), (-1450,
    5887,
    4234), (3850, -3034, 5537)), 4, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0264 : BasePool := (.node gPool3p79_pool79_part_0262
    gPool3p79_pool79_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0265 : BasePool := (.leaf ⟨((4705, -5434, -1738), (4730,
    4975,
    -2750), (3190, 638, 6641)), 4, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0266 : BasePool := (.leaf ⟨((-2975, 6082, 2974), (5950,
    799,
    4318),
    (3230, 4130, -5215)), 1, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0267 : BasePool := (.node gPool3p79_pool79_part_0265
    gPool3p79_pool79_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0268 : BasePool := (.node gPool3p79_pool79_part_0264
    gPool3p79_pool79_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0269 : BasePool := (.node gPool3p79_pool79_part_0261
    gPool3p79_pool79_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0270 : BasePool := (.leaf ⟨((6671, 1778, -2650),
    (-1490, -3695, -6230), (-2822, 6154, -2975)), 1, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0271 : BasePool := (.leaf ⟨((5185, 2822, 4454),
    (4730, 271, -5678), (-2330, 6830, -1615)), 4, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0272 : BasePool := (.node gPool3p79_pool79_part_0270
    gPool3p79_pool79_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0273 : BasePool := (.leaf ⟨((5425, 3850, 3230),
    (442, 4369, -5950), (-5006, 4558, 2975)), 2, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0274 : BasePool := (.leaf ⟨((-4895, -2890, -4730),
    (-5542, 2431, 4250), (-106, 6358, -3775)), 3, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0275 : BasePool := (.node gPool3p79_pool79_part_0273
    gPool3p79_pool79_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0276 : BasePool := (.node gPool3p79_pool79_part_0272
    gPool3p79_pool79_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0277 : BasePool := (.leaf ⟨((5857, 4426,
    890), (-2074, 1343, 6970), (4010, -5770, 2305)), 2, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0278 : BasePool := (.leaf ⟨((5857, -890, -4426),
    (4010, -2305, 5770), (-2074, -6970, -1343)), 2, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0279 : BasePool := (.node gPool3p79_pool79_part_0277
    gPool3p79_pool79_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0280 : BasePool := (.leaf ⟨((-6641, 2750,
    -1738), (638, 4975, 5434), (3190, 4730, -4705)), 4, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0281 : BasePool := (.leaf ⟨((4561, -4130, -4102),
    (-4802, -5615, 314), (-3290, 2470, -6145)), 2, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0282 : BasePool := (.node gPool3p79_pool79_part_0280
    gPool3p79_pool79_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0283 : BasePool := (.node gPool3p79_pool79_part_0279
    gPool3p79_pool79_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0284 : BasePool := (.node gPool3p79_pool79_part_0276
    gPool3p79_pool79_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0285 : BasePool := (.node gPool3p79_pool79_part_0269
    gPool3p79_pool79_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0286 : BasePool := (.leaf ⟨((785, 1766, 7138), (4730,
    5375,
    -1850), (-5630, 4762, -559)), 2, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0287 : BasePool := (.leaf ⟨((-5185, 4586, 2602), (5270,
    4625, 2350), (-170, 3502, -6511)), 2, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0288 : BasePool := (.node gPool3p79_pool79_part_0286
    gPool3p79_pool79_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0289 : BasePool := (.leaf ⟨((-1679, 4790, 5378), (-6022,
    2095, -3746), (-3950, -5230, 3425)), 4, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0290 : BasePool := (.leaf ⟨((-5137, -4730, 2434), (950,
    -4145, -6050), (5234, -3890, 3487)), 4, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0291 : BasePool := (.node gPool3p79_pool79_part_0289
    gPool3p79_pool79_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0292 : BasePool := (.node gPool3p79_pool79_part_0288
    gPool3p79_pool79_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0293 : BasePool := (.leaf ⟨((7295, -670, -1010), (926,
    -895,
    7282), (-782, -7310, -799)), 2, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0294 : BasePool := (.leaf ⟨((7135, -230, 1930), (-1178,
    5329, 4990), (-1546, -5122, 5105)), 1, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0295 : BasePool := (.node gPool3p79_pool79_part_0293
    gPool3p79_pool79_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0296 : BasePool := (.leaf ⟨((209, -5962, 4370), (-6970,
    -1615, -1870), (2462, -4066, -5665)), 1, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0297 : BasePool := (.leaf ⟨((-1105, 2210, -6970), (3250,
    6463, 1534), (6550, -2834, -1937)), 1, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0298 : BasePool := (.node gPool3p79_pool79_part_0296
    gPool3p79_pool79_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0299 : BasePool := (.node gPool3p79_pool79_part_0295
    gPool3p79_pool79_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0300 : BasePool := (.node gPool3p79_pool79_part_0292
    gPool3p79_pool79_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0301 : BasePool := (.leaf ⟨((-6385, 986, 3598), (3130,
    -2465, 6230), (2030, 6902, 1711)), 2,
    5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0302 : BasePool := (.leaf ⟨((5665, -3214, -3502), (4370,
    5665, 1870), (1870, -3502, 6239)), 4, 5, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0303 : BasePool := (.node gPool3p79_pool79_part_0301
    gPool3p79_pool79_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0304 : BasePool := (.leaf ⟨((-4465, 4886, 3298), (-4970,
    -5345, 1190), (3170, -1498, 6511)), 2, 5, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0305 : BasePool := (.leaf ⟨((4417, -5306, 2650), (-106,
    3233, 6650), (-5930, -4010, 1855)), 1, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0306 : BasePool := (.node gPool3p79_pool79_part_0304
    gPool3p79_pool79_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0307 : BasePool := (.node gPool3p79_pool79_part_0303
    gPool3p79_pool79_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0308 : BasePool := (.leaf ⟨((-4495, 5510, 2030), (3962,
    959,
    6170), (4334, 4838, -3535)), 1, 4, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0309 : BasePool := (.leaf ⟨((-1615, 5678, 4454), (-6830,
    271, -2822), (-2330, -4730, 5185)), 1, 5, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0310 : BasePool := (.node gPool3p79_pool79_part_0308
    gPool3p79_pool79_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0311 : BasePool := (.leaf ⟨((1105, 170, -7310), (-7226,
    -1105, -1118), (-1118, 7310, 1)), 3, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0312 : BasePool := (.leaf ⟨((1343, 6970, 2074), (-5770,
    2305, -4010), (-4426, -890, 5857)), 4, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0313 : BasePool := (.node gPool3p79_pool79_part_0311
    gPool3p79_pool79_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0314 : BasePool := (.node gPool3p79_pool79_part_0310
    gPool3p79_pool79_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0315 : BasePool := (.node gPool3p79_pool79_part_0307
    gPool3p79_pool79_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0316 : BasePool := (.node gPool3p79_pool79_part_0300
    gPool3p79_pool79_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0317 : BasePool := (.node gPool3p79_pool79_part_0285
    gPool3p79_pool79_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0318 : BasePool := (.leaf ⟨((1601, 4118, -5930), (6970,
    -2465, 170), (-1882,
    -5626, -4415)), 2, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0319 : BasePool := (.leaf ⟨((2623, 50, 6914), (-4990,
    -5105,
    1930), (4786, -5350,
    -1777)), 4, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0320 : BasePool := (.node gPool3p79_pool79_part_0318
    gPool3p79_pool79_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0321 : BasePool := (.leaf ⟨((-4495, 5270, -2590), (406,
    -2975, -6758), (-5858,
    -4250, 1519)), 1, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0322 : BasePool := (.leaf ⟨((-6257, 3730, 1274), (350,
    -1855, 7150), (3926, 6110,
    1393)), 2, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0323 : BasePool := (.node gPool3p79_pool79_part_0321
    gPool3p79_pool79_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0324 : BasePool := (.node gPool3p79_pool79_part_0320
    gPool3p79_pool79_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0325 : BasePool := (.leaf ⟨((-2927, -2570, -6286), (1190,
    6545, -3230),
    (6686, -2290, -2177)), 2, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0326 : BasePool := (.leaf ⟨((-5215, -4978, -1646),
    (-3230,
    4879, -4522),
    (4130, -2470, -5615)), 2, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0327 : BasePool := (.node gPool3p79_pool79_part_0325
    gPool3p79_pool79_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0328 : BasePool := (.leaf ⟨((5375, -4762, -1766), (-1850,
    559,
    -7138), (4730, 5630, -785)), 2, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0329 : BasePool := (.leaf ⟨((-1615, 7030, -1630), (-7174,
    -1745,
    -418), (-782, 1490, 7201)), 3, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0330 : BasePool := (.node gPool3p79_pool79_part_0328
    gPool3p79_pool79_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0331 : BasePool := (.node gPool3p79_pool79_part_0327
    gPool3p79_pool79_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0332 : BasePool := (.node gPool3p79_pool79_part_0324
    gPool3p79_pool79_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0333 : BasePool := (.leaf ⟨((-175, -7258,
    1406), (-6650, 769, 3142), (-3230, -1190, -6545)), 1, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0334 : BasePool := (.leaf ⟨((2975, 6374, 2282),
    (-5270, 3745, -3590), (-4250, -182, 6049)), 1, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0335 : BasePool := (.node gPool3p79_pool79_part_0333
    gPool3p79_pool79_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0336 : BasePool := (.leaf ⟨((5375, -4270,
    -2750), (-2674, 1025, -6818), (4318, 5950, -799)), 2, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0337 : BasePool := (.leaf ⟨((-3199, -4390,
    -5018), (6118, -4145, -274), (-2650, -4270, 5425)), 2, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0338 : BasePool := (.node gPool3p79_pool79_part_0336
    gPool3p79_pool79_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0339 : BasePool := (.node gPool3p79_pool79_part_0335
    gPool3p79_pool79_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0340 : BasePool := (.leaf ⟨((-3263, 1066, 6550), (-6634,
    -337, -3250), (-170, -7310, 1105)), 1, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0341 : BasePool := (.leaf ⟨((4561, -2198, -5390), (-1190,
    -7055, 1870), (-5698, -286, -4705)), 1, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0342 : BasePool := (.node gPool3p79_pool79_part_0340
    gPool3p79_pool79_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0343 : BasePool := (.leaf ⟨((1855, 6110, 3730), (2338,
    -4159, 5650), (6766, -238, -2975)), 3, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0344 : BasePool := (.leaf ⟨((3311, -5410, 3802), (6398,
    3695, -314), (-1670, 3430, 6335)), 2, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0345 : BasePool := (.node gPool3p79_pool79_part_0343
    gPool3p79_pool79_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0346 : BasePool := (.node gPool3p79_pool79_part_0342
    gPool3p79_pool79_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0347 : BasePool := (.node gPool3p79_pool79_part_0339
    gPool3p79_pool79_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0348 : BasePool := (.node gPool3p79_pool79_part_0332
    gPool3p79_pool79_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0349 : BasePool := (.leaf ⟨((-559, -6538, -3410), (-7370,
    385, 470), (-238, 3434, -6545)),
    2, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0350 : BasePool := (.leaf ⟨((-4975, 5434, 638), (-4730,
    -4705, 3190), (2750, 1738, 6641)), 3, 6,
    13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0351 : BasePool := (.node gPool3p79_pool79_part_0349
    gPool3p79_pool79_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0352 : BasePool := (.leaf ⟨((-2849, -6790, -682), (6182,
    -2255, -3374), (2890, -1870, 6545)), 4,
    2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0353 : BasePool := (.leaf ⟨((-2975, -6154, 2822), (-1270,
    3535, 6370), (-6650, 2078, -2479)), 4, 6,
    10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0354 : BasePool := (.node gPool3p79_pool79_part_0352
    gPool3p79_pool79_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0355 : BasePool := (.node gPool3p79_pool79_part_0351
    gPool3p79_pool79_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0356 : BasePool := (.leaf ⟨((-5185, -4846, -2078),
    (-1870,
    4415, -5630), (4930, -3422,
    -4321)), 2, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0357 : BasePool := (.leaf ⟨((6511, 1798, -3010), (-1190,
    7105, 1670), (3298, -986,
    6545)), 2, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0358 : BasePool := (.node gPool3p79_pool79_part_0356
    gPool3p79_pool79_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0359 : BasePool := (.leaf ⟨((1265, -5830, -4370), (2438,
    -3841, 5830), (-6866,
    -2438, 1265)), 2, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0360 : BasePool := (.leaf ⟨((-1105, -950, 7250), (170,
    7327,
    986), (-7310, 314,
    -1073)), 3, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0361 : BasePool := (.node gPool3p79_pool79_part_0359
    gPool3p79_pool79_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0362 : BasePool := (.node gPool3p79_pool79_part_0358
    gPool3p79_pool79_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0363 : BasePool := (.node gPool3p79_pool79_part_0355
    gPool3p79_pool79_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0364 : BasePool := (.leaf ⟨((-1105, -7250, 950), (7310,
    -1073,
    314), (-170, 986, 7327)), 3, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0365 : BasePool := (.leaf ⟨((3409, 3338, 5650), (70,
    -6385,
    3730), (6562,
    -1666, -2975)), 3, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0366 : BasePool := (.node gPool3p79_pool79_part_0364
    gPool3p79_pool79_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0367 : BasePool := (.leaf ⟨((2975, 5950, -3230), (-6082,
    799, -4130),
    (-2974, 4318, 5215)), 4, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0368 : BasePool := (.leaf ⟨((4465, 3170, 4970), (-3298,
    6511, -1190), (-4886,
    -1498, 5345)), 4, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0369 : BasePool := (.node gPool3p79_pool79_part_0367
    gPool3p79_pool79_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0370 : BasePool := (.node gPool3p79_pool79_part_0366
    gPool3p79_pool79_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0371 : BasePool := (.leaf ⟨((4753, -5110, -2446), (4250,
    1105,
    5950), (-3746, -5230, 3647)), 4, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0372 : BasePool := (.leaf ⟨((-2975, 6770, -50), (-1666,
    -785,
    -7162), (-6562, -2870, 1841)), 3, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0373 : BasePool := (.node gPool3p79_pool79_part_0371
    gPool3p79_pool79_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0374 : BasePool := (.leaf ⟨((-5887, 3034, -3290), (4234,
    5537, -2470), (1450, -3850, -6145)), 4, 1, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0375 : BasePool := (.leaf ⟨((-4751, -3670, -4318),
    (-2182,
    6385, -3026), (5230, -670, -5185)), 4, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0376 : BasePool := (.node gPool3p79_pool79_part_0374
    gPool3p79_pool79_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0377 : BasePool := (.node gPool3p79_pool79_part_0373
    gPool3p79_pool79_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0378 : BasePool := (.node gPool3p79_pool79_part_0370
    gPool3p79_pool79_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0379 : BasePool := (.node gPool3p79_pool79_part_0363
    gPool3p79_pool79_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0380 : BasePool := (.node gPool3p79_pool79_part_0348
    gPool3p79_pool79_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0381 : BasePool := (.node gPool3p79_pool79_part_0317
    gPool3p79_pool79_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0382 : BasePool := (.leaf ⟨((-4801, -5518, -1090),
    (-5570,
    4465, 1930), (-782, 2074, -7055)), 1, 1, 13,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0383 : BasePool := (.leaf ⟨((4145, 4730, 3890), (6074,
    -3775, -1882), (782, 4250, -6001)), 1, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0384 : BasePool := (.node gPool3p79_pool79_part_0382
    gPool3p79_pool79_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0385 : BasePool := (.leaf ⟨((3775, -6074, 1882), (-4730,
    -4145, -3890), (4250, 782, -6001)), 1, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0386 : BasePool := (.leaf ⟨((-5105, -5150, -1450), (3250,
    -4577, 4814), (-4250, 2686, 5423)), 2, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0387 : BasePool := (.node gPool3p79_pool79_part_0385
    gPool3p79_pool79_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0388 : BasePool := (.node gPool3p79_pool79_part_0384
    gPool3p79_pool79_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0389 : BasePool := (.leaf ⟨((2975, -6562, 1666), (5650,
    3409, 3338), (-3730, -70, 6385)), 2, 6, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0390 : BasePool := (.leaf ⟨((5809, 590, -4538), (1538,
    6655,
    2834), (4310, -3170, 5105)), 3, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0391 : BasePool := (.node gPool3p79_pool79_part_0389
    gPool3p79_pool79_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0392 : BasePool := (.leaf ⟨((6385, 1370, -3470), (-1286,
    7265, 502), (3502, 170, 6511)), 3, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0393 : BasePool := (.leaf ⟨((2575, -5230, 4550), (-5746,
    1105, 4522), (-3878, -5110, -3679)), 4, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0394 : BasePool := (.node gPool3p79_pool79_part_0392
    gPool3p79_pool79_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0395 : BasePool := (.node gPool3p79_pool79_part_0391
    gPool3p79_pool79_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0396 : BasePool := (.node gPool3p79_pool79_part_0388
    gPool3p79_pool79_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0397 : BasePool := (.leaf ⟨((-1727, 6050, -3886), (6670,
    -145, -3190), (-2686, -4250,
    -5423)), 4, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0398 : BasePool := (.leaf ⟨((4561, 5390, 2198), (5698,
    -4705, -286), (1190, 1870, -7055)),
    4, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0399 : BasePool := (.node gPool3p79_pool79_part_0397
    gPool3p79_pool79_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0400 : BasePool := (.leaf ⟨((3775, 6074, -1882), (4730,
    -4145, -3890), (-4250, 782,
    -6001)), 4, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0401 : BasePool := (.leaf ⟨((-5215, -1646, -4978), (4130,
    -5615, -2470), (-3230, -4522,
    4879)), 3, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0402 : BasePool := (.node gPool3p79_pool79_part_0400
    gPool3p79_pool79_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0403 : BasePool := (.node gPool3p79_pool79_part_0399
    gPool3p79_pool79_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0404 : BasePool := (.leaf ⟨((4945, 4690, 2870), (1442,
    -4831, 5410), (5306,
    -3058, -4145)), 2, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0405 : BasePool := (.leaf ⟨((-3535, 6370, 1270), (-5326,
    -2015, -4718), (-3718,
    -3170, 5551)), 4, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0406 : BasePool := (.node gPool3p79_pool79_part_0404
    gPool3p79_pool79_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0407 : BasePool := (.leaf ⟨((5375, -4730, -1850), (-1766,
    785, -7138),
    (4762, 5630, -559)), 4, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0408 : BasePool := (.leaf ⟨((-5455, -3470, -3590),
    (-3890,
    6287, -166), (3130,
    1766, -6463)), 4, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0409 : BasePool := (.node gPool3p79_pool79_part_0407
    gPool3p79_pool79_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0410 : BasePool := (.node gPool3p79_pool79_part_0406
    gPool3p79_pool79_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0411 : BasePool := (.node gPool3p79_pool79_part_0403
    gPool3p79_pool79_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0412 : BasePool := (.node gPool3p79_pool79_part_0396
    gPool3p79_pool79_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0413 : BasePool := (.leaf ⟨((-2191, -6962, 1190),
    (-6910, 1855, -1870), (1462, -1666, -7055)), 3, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0414 : BasePool := (.leaf ⟨((-3953, -5846, -2210),
    (6154, -4097, -170), (-1090, -1930, 7055)), 1, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0415 : BasePool := (.node gPool3p79_pool79_part_0413
    gPool3p79_pool79_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0416 : BasePool := (.leaf ⟨((1327, -3514,
    6370), (4186, -4927, -3590), (5950, 4250, 1105)), 3, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0417 : BasePool := (.leaf ⟨((-5279, 1610, -4922),
    (-4922, -3745, 4054), (-1610, 6170, 3745)), 3, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0418 : BasePool := (.node gPool3p79_pool79_part_0416
    gPool3p79_pool79_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0419 : BasePool := (.node gPool3p79_pool79_part_0415
    gPool3p79_pool79_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0420 : BasePool := (.leaf ⟨((5615,
    4030, 2630), (-1822, 5521, -4570), (-4454, 2822, 5185)), 3, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0421 : BasePool := (.leaf ⟨((-2095, 5230,
    4790), (-6830, -2833, 106), (1910, -4394, 5633)), 3, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0422 : BasePool := (.node gPool3p79_pool79_part_0420
    gPool3p79_pool79_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0423 : BasePool := (.leaf ⟨((7265, -1094,
    842), (170, 5185, 5270), (-1370, -5158, 5119)), 3, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0424 : BasePool := (.leaf ⟨((-4465, 3298, 4886),
    (3170, 6511, -1498), (-4970, 1190, -5345)), 3, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0425 : BasePool := (.node gPool3p79_pool79_part_0423
    gPool3p79_pool79_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0426 : BasePool := (.node gPool3p79_pool79_part_0422
    gPool3p79_pool79_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0427 : BasePool := (.node gPool3p79_pool79_part_0419
    gPool3p79_pool79_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0428 : BasePool := (.leaf ⟨((5345, 3010, 4130), (3262,
    2591,
    -6110), (-3934, 6238, 545)), 3, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0429 : BasePool := (.leaf ⟨((6719,
    -2870, 1142), (2842, 6815, 406), (-1210, 70, 7295)), 3, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0430 : BasePool := (.node gPool3p79_pool79_part_0428
    gPool3p79_pool79_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0431 : BasePool := (.leaf ⟨((4369,
    -3850, -4558), (-442, 5425, -5006), (5950, 3230, 2975)), 4, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0432 : BasePool := (.leaf ⟨((145, -1450,
    -7250), (-7370, -607, -26), (-590, 7226, -1457)), 3, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0433 : BasePool := (.node gPool3p79_pool79_part_0431
    gPool3p79_pool79_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0434 : BasePool := (.node gPool3p79_pool79_part_0430
    gPool3p79_pool79_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0435 : BasePool := (.leaf ⟨((4145, -1450, 5950), (2870,
    -5887, -3434), (5410, 4234, -2737)), 2, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0436 : BasePool := (.leaf ⟨((5615, -314, 4802), (-2470,
    6145, 3290), (-4130, -4102, 4561)), 3, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0437 : BasePool := (.node gPool3p79_pool79_part_0435
    gPool3p79_pool79_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0438 : BasePool := (.leaf ⟨((-4097, 170, -6154), (-5930,
    -2095, 3890), (-1654, 7090, 1297)), 4, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0439 : BasePool := (.leaf ⟨((-4097, 6154, -170), (-1654,
    -1297, -7090), (-5930, -3890, 2095)), 1, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0440 : BasePool := (.node gPool3p79_pool79_part_0438
    gPool3p79_pool79_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0441 : BasePool := (.node gPool3p79_pool79_part_0437
    gPool3p79_pool79_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0442 : BasePool := (.node gPool3p79_pool79_part_0434
    gPool3p79_pool79_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0443 : BasePool := (.node gPool3p79_pool79_part_0427
    gPool3p79_pool79_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0444 : BasePool := (.node gPool3p79_pool79_part_0412
    gPool3p79_pool79_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0445 : BasePool := (.leaf ⟨((-625, 4730, -5650), (-1126,
    -5665, -4618),
    (-7282, 470, 1199)), 1, 2, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0446 : BasePool := (.leaf ⟨((-3089, -530, -6698), (6302,
    -2785, -2686),
    (-2330, -6830, 1615)), 1, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0447 : BasePool := (.node gPool3p79_pool79_part_0445
    gPool3p79_pool79_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0448 : BasePool := (.leaf ⟨((4625, -4646, -3422), (-5270,
    -1615,
    -4930), (2350, 5522, -4321)), 4, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0449 : BasePool := (.leaf ⟨((-1393, -7150, 1274), (6110,
    -1855,
    -3730), (3926, 350, 6257)), 1, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0450 : BasePool := (.node gPool3p79_pool79_part_0448
    gPool3p79_pool79_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0451 : BasePool := (.node gPool3p79_pool79_part_0447
    gPool3p79_pool79_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0452 : BasePool := (.leaf ⟨((4913, 1010, -5434),
    (-2210, -6305, -3170), (-5066, 3730, -3887)), 1, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0453 : BasePool := (.leaf ⟨((-5425, 1826, 4682),
    (-3230, -6545, -1190), (3850, -2918, 5599)), 1, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0454 : BasePool := (.node gPool3p79_pool79_part_0452
    gPool3p79_pool79_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0455 : BasePool := (.leaf ⟨((-4607, 2926,
    -4990), (-5474, -143, 4970), (1870, 6790, 2255)), 2, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0456 : BasePool := (.leaf ⟨((-6593, -1330,
    3074), (-1630, -4655, -5510), (2926, -5590, 3857)), 4, 3, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0457 : BasePool := (.node gPool3p79_pool79_part_0455
    gPool3p79_pool79_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0458 : BasePool := (.node gPool3p79_pool79_part_0454
    gPool3p79_pool79_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0459 : BasePool := (.node gPool3p79_pool79_part_0451
    gPool3p79_pool79_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0460 : BasePool := (.leaf ⟨((-559, -4762, 5630), (1850,
    5375, 4730), (-7138, 1766, 785)), 1, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0461 : BasePool := (.leaf ⟨((7055, 170, -2210), (2074,
    2095,
    6782), (782, -7090, 1951)), 2, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0462 : BasePool := (.node gPool3p79_pool79_part_0460
    gPool3p79_pool79_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0463 : BasePool := (.leaf ⟨((1135, -4270, 5930), (-7294,
    -1025, 658), (442, -5950, -4369)), 4, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0464 : BasePool := (.leaf ⟨((1343, 4426, 5770), (2074,
    -5857, 4010), (6970, 890, -2305)), 4, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0465 : BasePool := (.node gPool3p79_pool79_part_0463
    gPool3p79_pool79_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0466 : BasePool := (.node gPool3p79_pool79_part_0462
    gPool3p79_pool79_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0467 : BasePool := (.leaf ⟨((4255, -3698, -4786), (-4510,
    -5839, 502), (-4030, 2630, -5615)), 2, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0468 : BasePool := (.leaf ⟨((6305, -1010, -3730), (-2210,
    4913, -5066), (3170, 5434, 3887)), 3, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0469 : BasePool := (.node gPool3p79_pool79_part_0467
    gPool3p79_pool79_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0470 : BasePool := (.leaf ⟨((7105, 1270, 1610), (-986,
    -2975, 6698), (1798, -6650, -2689)), 2, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0471 : BasePool := (.leaf ⟨((-559, -3410, 6538), (-238,
    -6545, -3434), (7370, -470, 385)), 4, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0472 : BasePool := (.node gPool3p79_pool79_part_0470
    gPool3p79_pool79_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0473 : BasePool := (.node gPool3p79_pool79_part_0469
    gPool3p79_pool79_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0474 : BasePool := (.node gPool3p79_pool79_part_0466
    gPool3p79_pool79_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0475 : BasePool := (.node gPool3p79_pool79_part_0459
    gPool3p79_pool79_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0476 : BasePool := (.leaf ⟨((-5185, -2602, -4586), (170,
    -6511, 3502), (-5270, 2350,
    4625)), 2, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0477 : BasePool := (.leaf ⟨((-2305, -4010, -5770), (890,
    5857, -4426), (6970, -2074,
    -1343)), 3, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0478 : BasePool := (.node gPool3p79_pool79_part_0476
    gPool3p79_pool79_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0479 : BasePool := (.leaf ⟨((-1105, -5378, 4954), (7310,
    -929, 622), (170, 4990,
    5455)), 4, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0480 : BasePool := (.leaf ⟨((-1679, 3950, -6022), (5378,
    -3425, -3746), (-4790, -5230,
    -2095)), 4, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0481 : BasePool := (.node gPool3p79_pool79_part_0479
    gPool3p79_pool79_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0482 : BasePool := (.node gPool3p79_pool79_part_0478
    gPool3p79_pool79_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0483 : BasePool := (.leaf ⟨((3857, -1870, 6026), (2030,
    7055, 890),
    (-5974, 1190, 4193)), 1, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0484 : BasePool := (.leaf ⟨((961, 3190, 6602), (-5098,
    -4495, 2914), (5270,
    -4930, 1615)), 2, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0485 : BasePool := (.node gPool3p79_pool79_part_0483
    gPool3p79_pool79_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0486 : BasePool := (.leaf ⟨((-5521, 4030, 2822), (-1822,
    -5615, 4454), (4570,
    2630, 5185)), 3, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0487 : BasePool := (.leaf ⟨((5615, -2630, -4030), (4454,
    5185, 2822), (1822, -4570,
    5521)), 3, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0488 : BasePool := (.node gPool3p79_pool79_part_0486
    gPool3p79_pool79_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0489 : BasePool := (.node gPool3p79_pool79_part_0485
    gPool3p79_pool79_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0490 : BasePool := (.node gPool3p79_pool79_part_0482
    gPool3p79_pool79_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0491 : BasePool := (.leaf ⟨((4079, 1870, 5878), (-5678,
    -1615,
    4454), (2410, -6970, 545)), 4, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0492 : BasePool := (.leaf ⟨((-2849, -6790, 682), (6182,
    -2255, 3374),
    (-2890, 1870, 6545)), 3, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0493 : BasePool := (.node gPool3p79_pool79_part_0491
    gPool3p79_pool79_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0494 : BasePool := (.leaf ⟨((2623, -6914, -50), (-4786,
    -1777,
    -5350), (4990, 1930, -5105)), 1, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0495 : BasePool := (.leaf ⟨((3103, -5350, -4054), (-1450,
    -4895,
    5350), (-6554, -1450, -3103)), 4, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0496 : BasePool := (.node gPool3p79_pool79_part_0494
    gPool3p79_pool79_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0497 : BasePool := (.node gPool3p79_pool79_part_0493
    gPool3p79_pool79_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0498 : BasePool := (.leaf ⟨((6913, 2590, -434),
    (-2030, 4495, -5510), (-1666, 5270, 4913)), 1, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0499 : BasePool := (.leaf ⟨((-2767, -1094, 6770),
    (-6694, 2017, -2410), (-1490, -7030, -1745)), 3, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0500 : BasePool := (.node gPool3p79_pool79_part_0498
    gPool3p79_pool79_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0501 : BasePool := (.leaf ⟨((-7327, -986,
    -170), (-614, 5423, -4990), (790, -4930, -5455)), 4, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0502 : BasePool := (.leaf ⟨((-5185, -4730, -2330),
    (2822, 271, -6830), (4454, -5678, 1615)), 4, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0503 : BasePool := (.node gPool3p79_pool79_part_0501
    gPool3p79_pool79_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0504 : BasePool := (.node gPool3p79_pool79_part_0500
    gPool3p79_pool79_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0505 : BasePool := (.node gPool3p79_pool79_part_0497
    gPool3p79_pool79_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0506 : BasePool := (.node gPool3p79_pool79_part_0490
    gPool3p79_pool79_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0507 : BasePool := (.node gPool3p79_pool79_part_0475
    gPool3p79_pool79_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0508 : BasePool := (.node gPool3p79_pool79_part_0444
    gPool3p79_pool79_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0509 : BasePool := (.node gPool3p79_pool79_part_0381
    gPool3p79_pool79_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p79_pool79_part_0510 : BasePool := (.node gPool3p79_pool79_part_0254
    gPool3p79_pool79_part_0509)

/-- Generated certificate root. -/
noncomputable def pool79 : BasePool := gPool3p79_pool79_part_0510

theorem pool79_ok : poolValid 17 29 dirs17 dirs29 pool79 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
